#pragma once
#include "analyzer.hpp"
namespace ws {
struct Summary { size_t checks = 0, proved = 0, alarms = 0, definite = 0, witnessed = 0, notes = 0; };
Summary summarise(const Abs& A);
std::vector<const Alarm*> sortedAlarms(const Abs& A, bool notes);
std::string reportText(const Abs& A, bool explain);
std::string reportJson(const Abs& A);
std::string reportSarif(const Abs& A);
std::string reportHtml(const Abs& A);
std::string invariantsText(const Abs& A, const std::string& fn);
std::string invariantsJson(const Abs& A, const std::string& fn);
bool isNote(AK k);
}  // namespace ws
