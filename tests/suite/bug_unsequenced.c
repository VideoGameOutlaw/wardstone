int main(void) {
  int i = 1;
  i = i++ + 1; /* WS: unsequenced */
  return i;
}
