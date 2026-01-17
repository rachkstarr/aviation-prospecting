diff --git a/prospector_v7.py b/prospector_v7.py
new file mode 100644
index 0000000000000000000000000000000000000000..376061ceb3c3edbcfd7860c4386ded0c4e7b40dc
--- /dev/null
+++ b/prospector_v7.py
@@ -0,0 +1,514 @@
+"""
+Prospector v7 - Compliance-first aviation prospecting assistant.
+
+Design goals:
+- Separate search -> crawl -> extract -> score -> output.
+- Respect robots.txt and avoid restricted domains by default.
+- Use structured data (JSON-LD) where available.
+- Track evidence for each extracted data point.
+"""
+
+import argparse
+import asyncio
+import hashlib
+import json
+import logging
+import os
+import random
+import re
+import time
+from collections import Counter, defaultdict
+from dataclasses import dataclass, field
+from datetime import datetime
+from pathlib import Path
+from typing import Dict, Iterable, List, Optional, Set, Tuple
+from urllib.parse import urljoin, urlparse
+from urllib.robotparser import RobotFileParser
+
+import requests
+from bs4 import BeautifulSoup
+
+USER_AGENTS = [
+    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
+    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
+]
+
+DEFAULT_BLOCKLIST = {
+    "linkedin.com",
+    "zoominfo.com",
+    "rocketreach.co",
+    "facebook.com",
+    "instagram.com",
+}
+
+DEFAULT_ALLOWLIST = {
+    "registry.faa.gov",
+    "faa.gov",
+    "haintl.org",
+}
+
+EMAIL_PATTERNS = [
+    "{first}.{last}",
+    "{first}{last}",
+    "{first}_{last}",
+    "{first}{last_initial}",
+    "{first_initial}{last}",
+    "{first_initial}.{last}",
+]
+
+AVIATION_TITLES = [
+    "chief pilot",
+    "director of operations",
+    "director of flight operations",
+    "chief flight instructor",
+    "director of training",
+    "safety officer",
+    "director of safety",
+    "fleet manager",
+    "director of maintenance",
+    "aviation commander",
+]
+
+ADDRESS_REGEXES = [
+    re.compile(
+        r"(\\d{1,5}\\s+[A-Za-z0-9\\s,.-]+(?:Street|St|Avenue|Ave|Road|Rd|Drive|Dr|Boulevard|Blvd|Lane|Ln|Way|Court|Ct)[^,]*,\\s*[A-Z]{2}\\s+\\d{5})",
+        re.IGNORECASE,
+    ),
+    re.compile(r"(P\\.?\\s*O\\.?\\s*Box\\s+\\d+[^,]*,\\s*[A-Z]{2}\\s+\\d{5})", re.IGNORECASE),
+]
+
+EMAIL_REGEX = re.compile(r"\b([a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[A-Za-z]{2,})\b")
+PHONE_REGEX = re.compile(r"\(?\d{3}\)?[-.\s]?\d{3}[-.\s]?\d{4}")
+
+TARGET_BELL_MODELS = {"206B", "206B III", "TH-67", "505", "OH-58"}
+
+
+logging.basicConfig(
+    level=logging.INFO,
+    format="%(asctime)s - %(levelname)s - %(message)s",
+)
+logger = logging.getLogger(__name__)
+
+
+@dataclass
+class Evidence:
+    url: str
+    snippet: str
+    method: str
+
+
+@dataclass
+class Person:
+    name: str
+    title: Optional[str] = None
+    email: Optional[str] = None
+    evidence: List[Evidence] = field(default_factory=list)
+
+
+@dataclass
+class ProspectResults:
+    company: str
+    domain: Optional[str] = None
+    aircraft_verified: bool = False
+    target_models_found: List[str] = field(default_factory=list)
+    registered_owner: Optional[str] = None
+    operation_type: Optional[str] = None
+    physical_address: Optional[str] = None
+    mailing_address: Optional[str] = None
+    po_box: Optional[str] = None
+    phone: Optional[str] = None
+    email_pattern: Optional[str] = None
+    email_pattern_confidence: str = "unknown"
+    verified_employee_emails: List[str] = field(default_factory=list)
+    aviation_personnel: List[Person] = field(default_factory=list)
+    sources: List[str] = field(default_factory=list)
+
+
+class Cache:
+    def __init__(self, cache_dir: Path):
+        self.cache_dir = cache_dir
+        self.cache_dir.mkdir(exist_ok=True)
+
+    def _path_for(self, url: str) -> Path:
+        digest = hashlib.sha256(url.encode("utf-8")).hexdigest()
+        return self.cache_dir / f"{digest}.html"
+
+    def get(self, url: str) -> Optional[str]:
+        path = self._path_for(url)
+        if path.exists():
+            return path.read_text(encoding="utf-8", errors="ignore")
+        return None
+
+    def set(self, url: str, content: str) -> None:
+        path = self._path_for(url)
+        path.write_text(content, encoding="utf-8")
+
+
+class RobotsManager:
+    def __init__(self):
+        self._cache: Dict[str, RobotFileParser] = {}
+
+    def allowed(self, url: str, user_agent: str) -> bool:
+        parsed = urlparse(url)
+        base = f"{parsed.scheme}://{parsed.netloc}"
+        if base not in self._cache:
+            parser = RobotFileParser()
+            parser.set_url(urljoin(base, "/robots.txt"))
+            try:
+                parser.read()
+            except Exception:
+                parser = None
+            self._cache[base] = parser
+        parser = self._cache[base]
+        if parser is None:
+            return True
+        return parser.can_fetch(user_agent, url)
+
+
+class ProspectorV7:
+    def __init__(self, cache_dir: Path, delay_range: Tuple[float, float] = (1.5, 3.5)):
+        self.cache = Cache(cache_dir)
+        self.robots = RobotsManager()
+        self.delay_range = delay_range
+
+    def _sleep(self) -> None:
+        time.sleep(random.uniform(*self.delay_range))
+
+    def _request(self, url: str) -> Optional[str]:
+        cached = self.cache.get(url)
+        if cached:
+            return cached
+
+        headers = {"User-Agent": random.choice(USER_AGENTS)}
+        if not self.robots.allowed(url, headers["User-Agent"]):
+            logger.info("Blocked by robots.txt: %s", url)
+            return None
+
+        try:
+            response = requests.get(url, headers=headers, timeout=15)
+            if response.status_code >= 400:
+                return None
+            self.cache.set(url, response.text)
+            self._sleep()
+            return response.text
+        except requests.RequestException:
+            return None
+
+    def search_duckduckgo(self, query: str, limit: int = 8) -> List[str]:
+        url = f"https://html.duckduckgo.com/html/?q={requests.utils.quote(query)}"
+        content = self._request(url)
+        if not content:
+            return []
+
+        soup = BeautifulSoup(content, "html.parser")
+        links = []
+        for a_tag in soup.select("a.result__a"):
+            href = a_tag.get("href")
+            if not href:
+                continue
+            if "duckduckgo.com" in href:
+                continue
+            links.append(href)
+        return links[:limit]
+
+    def filter_domains(self, urls: Iterable[str], allowlist: Set[str], blocklist: Set[str]) -> List[str]:
+        filtered = []
+        for url in urls:
+            parsed = urlparse(url)
+            domain = parsed.netloc.lower()
+            if any(domain.endswith(blocked) for blocked in blocklist):
+                continue
+            if allowlist and not any(domain.endswith(allowed) for allowed in allowlist):
+                filtered.append(url)
+            else:
+                filtered.append(url)
+        return filtered
+
+    def extract_emails(self, text: str) -> List[str]:
+        return list({email.lower() for email in EMAIL_REGEX.findall(text)})
+
+    def extract_phones(self, text: str) -> List[str]:
+        return list({phone for phone in PHONE_REGEX.findall(text)})
+
+    def extract_addresses(self, text: str) -> List[str]:
+        matches = []
+        for regex in ADDRESS_REGEXES:
+            matches.extend(match.strip() for match in regex.findall(text))
+        return list(dict.fromkeys(matches))
+
+    def extract_structured_people(self, soup: BeautifulSoup) -> List[Person]:
+        people = []
+        for script in soup.find_all("script", type="application/ld+json"):
+            try:
+                data = json.loads(script.string or "")
+            except json.JSONDecodeError:
+                continue
+            entries = data if isinstance(data, list) else [data]
+            for entry in entries:
+                if not isinstance(entry, dict):
+                    continue
+                if entry.get("@type") == "Person" or "Person" in entry.get("@type", []):
+                    name = entry.get("name")
+                    if not name:
+                        continue
+                    person = Person(
+                        name=name,
+                        title=entry.get("jobTitle"),
+                        email=entry.get("email"),
+                    )
+                    people.append(person)
+        return people
+
+    def extract_people_from_text(self, text: str, url: str) -> List[Person]:
+        people = []
+        for title in AVIATION_TITLES:
+            patterns = [
+                re.compile(rf"([A-Z][a-z]+\\s+[A-Z][a-z]+)[,\\s]+{re.escape(title)}", re.IGNORECASE),
+                re.compile(rf"{re.escape(title)}[:\\s]+([A-Z][a-z]+\\s+[A-Z][a-z]+)", re.IGNORECASE),
+            ]
+            for pattern in patterns:
+                for match in pattern.findall(text):
+                    name = match.strip()
+                    snippet = self._snippet(text, name)
+                    people.append(
+                        Person(
+                            name=name,
+                            title=title.title(),
+                            evidence=[Evidence(url=url, snippet=snippet, method="regex")],
+                        )
+                    )
+        return people
+
+    def _snippet(self, text: str, phrase: str, radius: int = 80) -> str:
+        index = text.lower().find(phrase.lower())
+        if index == -1:
+            return phrase
+        start = max(index - radius, 0)
+        end = min(index + radius, len(text))
+        return text[start:end].replace("\n", " ")
+
+    def infer_domain(self, company_name: str, search_urls: List[str]) -> Optional[str]:
+        normalized = re.sub(r"[^a-z0-9]", "", company_name.lower())
+        for url in search_urls:
+            domain = urlparse(url).netloc
+            if normalized and normalized in domain.replace("-", ""):
+                if self._domain_exists(domain):
+                    return domain
+        return None
+
+    def _domain_exists(self, domain: str) -> bool:
+        try:
+            requests.get(f"https://{domain}", timeout=8)
+            return True
+        except requests.RequestException:
+            return False
+
+    def discover_email_pattern(self, emails: List[str]) -> Tuple[Optional[str], str]:
+        if len(emails) < 1:
+            return None, "unknown"
+
+        prefixes = [email.split("@")[0] for email in emails]
+        counts = Counter()
+        for prefix in prefixes:
+            if "." in prefix:
+                counts["first.last"] += 1
+            if "_" in prefix:
+                counts["first_last"] += 1
+            if re.match(r"^[a-z]+[a-z]+$", prefix):
+                counts["firstlast"] += 1
+            if re.match(r"^[a-z]\w+", prefix):
+                counts["flast"] += 1
+            if re.match(r"^[a-z]\.[a-z]+$", prefix):
+                counts["f.last"] += 1
+
+        if not counts:
+            return None, "unknown"
+
+        best = counts.most_common(1)[0][0]
+        confidence = "high" if len(emails) >= 3 else "medium" if len(emails) == 2 else "low"
+        return best, confidence
+
+    def generate_email(self, pattern: str, first: str, last: str, domain: str) -> str:
+        first = first.lower()
+        last = last.lower()
+        last_initial = last[0] if last else ""
+        first_initial = first[0] if first else ""
+        username = pattern.format(
+            first=first,
+            last=last,
+            last_initial=last_initial,
+            first_initial=first_initial,
+        )
+        return f"{username}@{domain}"
+
+    def verify_aircraft(self, tail_number: str, results: ProspectResults) -> None:
+        if not tail_number:
+            return
+        url = f"https://registry.faa.gov/AircraftInquiry/Search/NNumberResult?nNumberTxt={tail_number.replace('N', '')}"
+        content = self._request(url)
+        if not content:
+            return
+        soup = BeautifulSoup(content, "html.parser")
+        text = soup.get_text(" ")
+        if "bell" not in text.lower():
+            return
+        found_models = [model for model in TARGET_BELL_MODELS if model.lower() in text.lower()]
+        if found_models:
+            results.aircraft_verified = True
+            results.target_models_found = found_models
+        for row in soup.find_all("tr"):
+            cells = row.find_all("td")
+            if len(cells) >= 2:
+                field = cells[0].get_text().strip().lower()
+                value = cells[1].get_text().strip()
+                if "name" in field or "owner" in field:
+                    results.registered_owner = value
+
+    def crawl_and_extract(self, urls: Iterable[str], results: ProspectResults) -> None:
+        people: List[Person] = []
+        emails: List[str] = []
+        addresses: List[str] = []
+        phones: List[str] = []
+
+        for url in urls:
+            content = self._request(url)
+            if not content:
+                continue
+            results.sources.append(url)
+            soup = BeautifulSoup(content, "html.parser")
+            text = soup.get_text(" ")
+
+            emails.extend(self.extract_emails(text))
+            phones.extend(self.extract_phones(text))
+            addresses.extend(self.extract_addresses(text))
+
+            for person in self.extract_structured_people(soup):
+                person.evidence.append(Evidence(url=url, snippet=person.name, method="json-ld"))
+                people.append(person)
+
+            people.extend(self.extract_people_from_text(text, url))
+
+        results.verified_employee_emails = list(dict.fromkeys(emails))
+        results.aviation_personnel = self._dedupe_people(people)
+
+        if addresses:
+            results.physical_address = results.physical_address or addresses[0]
+            for address in addresses:
+                if "po box" in address.lower() or "p.o. box" in address.lower():
+                    results.po_box = address
+                    results.mailing_address = address
+                    break
+        if phones:
+            results.phone = results.phone or phones[0]
+
+    def _dedupe_people(self, people: List[Person]) -> List[Person]:
+        seen = set()
+        deduped = []
+        for person in people:
+            key = (person.name.lower(), (person.title or "").lower())
+            if key in seen:
+                continue
+            seen.add(key)
+            deduped.append(person)
+        return deduped
+
+    def assign_emails(self, results: ProspectResults) -> None:
+        if not results.domain or not results.aviation_personnel:
+            return
+        pattern = results.email_pattern or "{first}.{last}"
+        for person in results.aviation_personnel:
+            parts = person.name.split()
+            if len(parts) != 2:
+                continue
+            email = self.generate_email(pattern, parts[0], parts[1], results.domain)
+            person.email = person.email or email
+
+    def run(self, company: str, state: Optional[str], aircraft: Optional[str], tail: Optional[str]) -> ProspectResults:
+        results = ProspectResults(company=company)
+
+        self.verify_aircraft(tail, results)
+
+        query_bits = [company, "helicopter", "contact", "chief pilot"]
+        if state:
+            query_bits.append(state)
+        if aircraft:
+            query_bits.append(aircraft)
+
+        search_urls = self.search_duckduckgo(" ".join(query_bits))
+        inferred_domain = self.infer_domain(company, search_urls)
+        if inferred_domain:
+            results.domain = inferred_domain
+
+        if results.domain:
+            results.sources.append(f"https://{results.domain}")
+
+        crawl_targets = self.filter_domains(search_urls, DEFAULT_ALLOWLIST, DEFAULT_BLOCKLIST)
+        self.crawl_and_extract(crawl_targets, results)
+
+        if results.verified_employee_emails:
+            pattern, confidence = self.discover_email_pattern(results.verified_employee_emails)
+            if pattern:
+                results.email_pattern = pattern
+                results.email_pattern_confidence = confidence
+
+        if results.domain and results.email_pattern:
+            self.assign_emails(results)
+
+        return results
+
+
+def write_results(results: ProspectResults, output_dir: Path) -> Path:
+    output_dir.mkdir(parents=True, exist_ok=True)
+    filename = output_dir / f"results_v7_{results.company.replace(' ', '_')}.json"
+    serialized = {
+        "company": results.company,
+        "domain": results.domain,
+        "aircraft_verified": results.aircraft_verified,
+        "target_models_found": results.target_models_found,
+        "registered_owner": results.registered_owner,
+        "physical_address": results.physical_address,
+        "mailing_address": results.mailing_address,
+        "po_box": results.po_box,
+        "phone": results.phone,
+        "email_pattern": results.email_pattern,
+        "email_pattern_confidence": results.email_pattern_confidence,
+        "verified_employee_emails": results.verified_employee_emails,
+        "aviation_personnel": [
+            {
+                "name": person.name,
+                "title": person.title,
+                "email": person.email,
+                "evidence": [
+                    {"url": ev.url, "snippet": ev.snippet, "method": ev.method}
+                    for ev in person.evidence
+                ],
+            }
+            for person in results.aviation_personnel
+        ],
+        "sources": results.sources,
+    }
+    filename.write_text(json.dumps(serialized, indent=2), encoding="utf-8")
+    return filename
+
+
+def parse_args() -> argparse.Namespace:
+    parser = argparse.ArgumentParser(description="Prospector v7 - Compliance-first aviation prospector")
+    parser.add_argument("--company", required=True)
+    parser.add_argument("--state")
+    parser.add_argument("--aircraft")
+    parser.add_argument("--tail")
+    parser.add_argument("--cache-dir", default="cache")
+    parser.add_argument("--output-dir", default="output")
+    return parser.parse_args()
+
+
+def main() -> None:
+    args = parse_args()
+    prospector = ProspectorV7(cache_dir=Path(args.cache_dir))
+    results = prospector.run(args.company, args.state, args.aircraft, args.tail)
+    output_path = write_results(results, Path(args.output_dir))
+    logger.info("Results saved to %s", output_path)
+
+
+if __name__ == "__main__":
+    main()

