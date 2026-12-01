#include "ast.hpp"

namespace ws {

Type* Types::mk(TK k, i64 size, int align, bool sgn) {
  all.push_back(std::make_unique<Type>());
  Type* t = all.back().get();
  t->k = k; t->size = size; t->align = align; t->sgn = sgn;
  return t;
}

Types::Types() {
  Void = mk(TK::Void, 1, 1, false);
  Bool = mk(TK::Bool, 1, 1, false);
  Char = mk(TK::Int, 1, 1, true);
  SChar = mk(TK::Int, 1, 1, true);
  UChar = mk(TK::Int, 1, 1, false);
  Short = mk(TK::Int, 2, 2, true);
  UShort = mk(TK::Int, 2, 2, false);
  Int = mk(TK::Int, 4, 4, true);
  UInt = mk(TK::Int, 4, 4, false);
  Long = mk(TK::Int, 8, 8, true);
  ULong = mk(TK::Int, 8, 8, false);
  Float = mk(TK::Float, 4, 4, true);
  Double = mk(TK::Float, 8, 8, true);
}

Type* Types::ptr(Type* t) {
  for (auto& x : all) if (x->k == TK::Ptr && x->elem == t) return x.get();
  Type* p = mk(TK::Ptr, 8, 8, false);
  p->elem = t;
  return p;
}
Type* Types::array(Type* t, i64 n) {
  Type* a = mk(TK::Array, n < 0 ? 0 : t->size * n, t->align, false);
  a->elem = t;
  a->count = n;
  return a;
}
Type* Types::func(Type* ret, std::vector<Type*> ps, bool variadic, bool noProto) {
  Type* f = mk(TK::Func, 1, 1, false);
  f->elem = ret;
  f->params = std::move(ps);
  f->variadic = variadic;
  f->noProto = noProto;
  return f;
}
Type* Types::record(const std::string& tag, bool isUnion) {
  recs.push_back(std::make_unique<Record>());
  Record* r = recs.back().get();
  r->tag = tag;
  r->isUnion = isUnion;
  Type* t = mk(TK::Struct, 0, 1, false);
  t->rec = r;
  return t;
}

// System V layout, including the rule that a bit-field may not straddle its unit.
void Types::layout(Type* t, Loc loc) {
  i64 bit = 0, size = 0;
  int align = 1;
  for (auto& f : t->rec->fields) {
    if (f.ty->size <= 0 && f.ty->k != TK::Array) throw CompileError(loc, "field '" + f.name + "' has incomplete type");
    if (f.ty->k == TK::Array && f.ty->count < 0) throw CompileError(loc, "flexible array members are not supported");
    if (f.bfOff >= 0) {
      i64 unit = f.ty->size * 8;
      if (t->rec->isUnion) bit = 0;
      if (f.bfW == 0) { bit = (bit + unit - 1) / unit * unit; continue; }
      if (bit / unit != (bit + f.bfW - 1) / unit) bit = (bit + unit - 1) / unit * unit;
      f.off = bit / unit * f.ty->size;
      f.bfOff = (int)(bit - f.off * 8);
      if (!f.name.empty()) align = std::max(align, f.ty->align);
      bit += f.bfW;
    } else {
      if (t->rec->isUnion) bit = 0;
      i64 b = (bit + 7) / 8;
      b = (b + f.ty->align - 1) / f.ty->align * f.ty->align;
      f.off = b;
      align = std::max(align, f.ty->align);
      bit = (b + f.ty->size) * 8;
    }
    size = std::max(size, (bit + 7) / 8);
  }
  std::vector<Field> keep;
  for (auto& f : t->rec->fields) if (!f.name.empty() || f.bfOff < 0) keep.push_back(f);
  t->rec->fields = keep;
  if (size == 0) throw CompileError(loc, "empty structures are not supported");
  t->align = align;
  t->size = (size + align - 1) / align * align;
  t->rec->complete = true;
}

std::string typeName(const Type* t) {
  switch (t->k) {
    case TK::Void: return "void";
    case TK::Bool: return "_Bool";
    case TK::Int: {
      std::string s = t->size == 1 ? "char" : t->size == 2 ? "short" : t->size == 4 ? "int" : "long";
      return t->sgn ? s : "unsigned " + s;
    }
    case TK::Float: return t->size == 4 ? "float" : "double";
    case TK::Ptr:
      if (t->elem->k == TK::Func) return typeName(t->elem->elem) + " (*)()";
      return typeName(t->elem) + " *";
    case TK::Array: return typeName(t->elem) + "[" + (t->count < 0 ? "" : std::to_string(t->count)) + "]";
    case TK::Struct: return std::string(t->rec->isUnion ? "union " : "struct ") + (t->rec->tag.empty() ? "<anonymous>" : t->rec->tag);
    case TK::Func: return typeName(t->elem) + " ()";
  }
  return "?";
}

bool sameType(const Type* a, const Type* b) {
  if (a == b) return true;
  if (a->k != b->k) return false;
  switch (a->k) {
    case TK::Void: case TK::Bool: return true;
    case TK::Int: case TK::Float: return a->size == b->size && a->sgn == b->sgn;
    case TK::Ptr: return sameType(a->elem, b->elem);
    case TK::Array: return sameType(a->elem, b->elem) && (a->count == b->count || a->count < 0 || b->count < 0);
    case TK::Struct: return a->rec == b->rec;
    case TK::Func: {
      if (!sameType(a->elem, b->elem)) return false;
      if (a->noProto || b->noProto) return true;
      if (a->params.size() != b->params.size() || a->variadic != b->variadic) return false;
      for (size_t i = 0; i < a->params.size(); i++) if (!sameType(a->params[i], b->params[i])) return false;
      return true;
    }
  }
  return false;
}

const char* opText(Op o) {
  static const char* t[] = {"+", "-", "*", "/", "%", "<<", ">>", "&", "|", "^", "<", "<=", ">", ">=", "==", "!=", "-", "~", "!"};
  return t[(int)o];
}

}  // namespace ws
