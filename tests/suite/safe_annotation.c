int main(void) {
  int x = __wardstone_int(0, 100);
  //@ assume x >= 10;
  int y = x - 10;
  /*@ assert y >= 0; */
  return y;
}
