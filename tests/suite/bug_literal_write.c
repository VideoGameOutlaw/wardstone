int main(void) {
  char *s = "abc";
  s[0] = 'x'; /* WS: read-only-write */
  return 0;
}
