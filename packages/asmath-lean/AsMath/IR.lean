import Lean

namespace AsMath

inductive Kind where
  | leastUpperBound
  | greatestLowerBound
  | meetEqBot
  | disjoint
  | le
  | unsupported
  deriving Lean.ToJson

inductive Operand where
  | var (name : String)
  | nat (value : Nat)
  | add (left right : Operand)
  deriving BEq

open Lean in
private def Operand.encode : Operand → Json
  | .var name => .str name
  | .nat n => Json.mkObj [("nat", .str (toString n))]
  | .add x y => Json.mkObj [("add", .arr #[x.encode, y.encode])]

instance : Lean.ToJson Operand where
  toJson := Operand.encode

abbrev Inequality := Operand × Operand

inductive Rule where
  | transitivity
  | addLeft
  | addRight
  | addBoth
  deriving Lean.ToJson

mutual
  inductive Certificate where
    | negated
    | given (source : Proof)
    | divide (source : Certificate)
    | combine (m n : Nat) (left right : Certificate)

  inductive Proof where
    | reference (name : String) (args : Inequality) (body : Proof)
    | contradiction (args : Inequality) (tree : Certificate)
    | assumption (name : String) (args : Inequality)
    | step (rule : Rule) (args : Inequality) (premises : Array Proof)
end

open Lean in
mutual
  private def Proof.encode (root : Bool) : Proof → Json
    | .reference name args body =>
      let step := Json.mkObj [("rule", "reference"), ("theorem", toJson name),
        ("premises", .arr #[body.encode false])]
      if root then step else Json.mkObj [("args", toJson args), ("proof", step)]
    | .contradiction args tree =>
      let step := Json.mkObj [("rule", "sumContradiction"), ("certificate", tree.encode)]
      if root then step else Json.mkObj [("args", toJson args), ("proof", step)]
    | .assumption name args =>
      let fact := Json.mkObj [("name", toJson name), ("args", toJson args)]
      if root then Json.mkObj [("rule", "assumption"), ("premises", .arr #[fact])] else fact
    | .step rule args premises =>
      let step := Json.mkObj [("rule", toJson rule), ("premises", .arr (premises.map (·.encode false)))]
      if root then step else Json.mkObj [("args", toJson args), ("proof", step)]

  private def Certificate.encode : Certificate → Json
    | .negated => "negated"
    | .given p => Json.mkObj [("given", p.encode false)]
    | .divide c => Json.mkObj [("divide", Json.mkObj [("source", c.encode)])]
    | .combine m n x y => Json.mkObj [("combine", Json.mkObj [
        ("m", .str (toString m)), ("n", .str (toString n)), ("left", x.encode), ("right", y.encode)])]
end

instance : Lean.ToJson Proof where
  toJson := Proof.encode true

structure Conclusion where
  name : String
  kind : Kind
  args : Array Operand := #[]
  proof? : Option Proof := none
  deriving Lean.ToJson

end AsMath
