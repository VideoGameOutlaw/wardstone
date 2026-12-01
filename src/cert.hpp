#pragma once
#include "analyzer.hpp"
namespace ws {
std::string writeCertificate(const Abs& A);
// Implemented in checker/checker.cpp, which shares no code with the analyser.
int checkCertificate(const std::string& text, std::string& report);
}
