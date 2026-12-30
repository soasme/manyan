import Manyanlib.Ref.Spec.ProveFlat
import Manyanlib.Ref.Spec.OpenOnError
import Manyanlib.Ref.Spec.Induction
import Manyanlib.Ref.Spec.Tla
import Manyanlib.Ref.Spec.Liveness
import Manyanlib.Ref.Spec.Diamond

/-! Goals of the theorems of module ChunkBig, one for each step of their
proofs: of every model of TLAPS's axioms, each constant of any value (`c`)
the assumptions hold of. Written by `manyan-sem prove`. -/

set_option linter.unusedVariables false
set_option autoImplicit false

set_option maxRecDepth 3488

namespace ChunkBig
open Manyanlib.Ref Manyanlib.Ref.Spec Manyanlib.Ref.Spec.Model
-- a theorem whose proof fails is left open, and the file builds
open Manyanlib.Ref.OpenOnError

def m : Module :=
  { name := "ChunkBig", extends_ := ["ChunkBigLib"], consts := [], vars := [],
    arities := [], locals := [], declAt := [],
    instances := [],
    assumes := [],
    defs := [
      ("TopBig", [], .op ">=" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.name "x", .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .int 1]),
      ("C0", [], .op "=" [.name "x", .int 0]),
      ("C1", [], .op "=" [.name "x", .int 1]),
      ("C2", [], .op "=" [.name "x", .int 2]),
      ("C3", [], .op "=" [.name "x", .int 3]),
      ("C4", [], .op "=" [.name "x", .int 4]),
      ("C5", [], .op "=" [.name "x", .int 5]),
      ("C6", [], .op "=" [.name "x", .int 6]),
      ("C7", [], .op "=" [.name "x", .int 7]),
      ("C8", [], .op "=" [.name "x", .int 8]),
      ("C9", [], .op "=" [.name "x", .int 9]),
      ("C10", [], .op "=" [.name "x", .int 10]),
      ("C11", [], .op "=" [.name "x", .int 11]),
      ("C12", [], .op "=" [.name "x", .int 12]),
      ("C13", [], .op "=" [.name "x", .int 13]),
      ("C14", [], .op "=" [.name "x", .int 14]),
      ("C15", [], .op "=" [.name "x", .int 15]),
      ("C16", [], .op "=" [.name "x", .int 16]),
      ("C17", [], .op "=" [.name "x", .int 17]),
      ("C18", [], .op "=" [.name "x", .int 18]),
      ("C19", [], .op "=" [.name "x", .int 19]),
      ("C20", [], .op "=" [.name "x", .int 20]),
      ("C21", [], .op "=" [.name "x", .int 21]),
      ("C22", [], .op "=" [.name "x", .int 22]),
      ("C23", [], .op "=" [.name "x", .int 23]),
      ("C24", [], .op "=" [.name "x", .int 24]),
      ("C25", [], .op "=" [.name "x", .int 25]),
      ("C26", [], .op "=" [.name "x", .int 26]),
      ("C27", [], .op "=" [.name "x", .int 27]),
      ("C28", [], .op "=" [.name "x", .int 28]),
      ("C29", [], .op "=" [.name "x", .int 29]),
      ("C30", [], .op "=" [.name "x", .int 30]),
      ("C31", [], .op "=" [.name "x", .int 31]),
      ("C32", [], .op "=" [.name "x", .int 32]),
      ("C33", [], .op "=" [.name "x", .int 33]),
      ("C34", [], .op "=" [.name "x", .int 34]),
      ("C35", [], .op "=" [.name "x", .int 35]),
      ("C36", [], .op "=" [.name "x", .int 36]),
      ("C37", [], .op "=" [.name "x", .int 37]),
      ("C38", [], .op "=" [.name "x", .int 38]),
      ("C39", [], .op "=" [.name "x", .int 39]),
      ("C40", [], .op "=" [.name "x", .int 40]),
      ("C41", [], .op "=" [.name "x", .int 41]),
      ("C42", [], .op "=" [.name "x", .int 42]),
      ("C43", [], .op "=" [.name "x", .int 43]),
      ("C44", [], .op "=" [.name "x", .int 44]),
      ("C45", [], .op "=" [.name "x", .int 45]),
      ("C46", [], .op "=" [.name "x", .int 46]),
      ("C47", [], .op "=" [.name "x", .int 47]),
      ("C48", [], .op "=" [.name "x", .int 48]),
      ("C49", [], .op "=" [.name "x", .int 49]),
      ("C50", [], .op "=" [.name "x", .int 50]),
      ("C51", [], .op "=" [.name "x", .int 51]),
      ("C52", [], .op "=" [.name "x", .int 52]),
      ("C53", [], .op "=" [.name "x", .int 53]),
      ("C54", [], .op "=" [.name "x", .int 54]),
      ("C55", [], .op "=" [.name "x", .int 55]),
      ("C56", [], .op "=" [.name "x", .int 56]),
      ("C57", [], .op "=" [.name "x", .int 57]),
      ("C58", [], .op "=" [.name "x", .int 58]),
      ("C59", [], .op "=" [.name "x", .int 59]),
      ("C60", [], .op "=" [.name "x", .int 60]),
      ("C61", [], .op "=" [.name "x", .int 61]),
      ("C62", [], .op "=" [.name "x", .int 62]),
      ("C63", [], .op "=" [.name "x", .int 63]),
      ("C64", [], .op "=" [.name "x", .int 64]),
      ("C65", [], .op "=" [.name "x", .int 65]),
      ("C66", [], .op "=" [.name "x", .int 66]),
      ("C67", [], .op "=" [.name "x", .int 67]),
      ("C68", [], .op "=" [.name "x", .int 68]),
      ("C69", [], .op "=" [.name "x", .int 69]),
      ("C70", [], .op "=" [.name "x", .int 70]),
      ("C71", [], .op "=" [.name "x", .int 71]),
      ("C72", [], .op "=" [.name "x", .int 72]),
      ("C73", [], .op "=" [.name "x", .int 73]),
      ("C74", [], .op "=" [.name "x", .int 74]),
      ("C75", [], .op "=" [.name "x", .int 75]),
      ("C76", [], .op "=" [.name "x", .int 76]),
      ("C77", [], .op "=" [.name "x", .int 77]),
      ("C78", [], .op "=" [.name "x", .int 78]),
      ("C79", [], .op "=" [.name "x", .int 79]),
      ("C80", [], .op "=" [.name "x", .int 80]),
      ("C81", [], .op "=" [.name "x", .int 81]),
      ("C82", [], .op "=" [.name "x", .int 82]),
      ("C83", [], .op "=" [.name "x", .int 83]),
      ("C84", [], .op "=" [.name "x", .int 84]),
      ("C85", [], .op "=" [.name "x", .int 85]),
      ("C86", [], .op "=" [.name "x", .int 86]),
      ("C87", [], .op "=" [.name "x", .int 87]),
      ("C88", [], .op "=" [.name "x", .int 88]),
      ("C89", [], .op "=" [.name "x", .int 89]),
      ("C90", [], .op "=" [.name "x", .int 90]),
      ("C91", [], .op "=" [.name "x", .int 91]),
      ("C92", [], .op "=" [.name "x", .int 92]),
      ("C93", [], .op "=" [.name "x", .int 93]),
      ("C94", [], .op "=" [.name "x", .int 94]),
      ("C95", [], .op "=" [.name "x", .int 95]),
      ("C96", [], .op "=" [.name "x", .int 96]),
      ("C97", [], .op "=" [.name "x", .int 97]),
      ("C98", [], .op "=" [.name "x", .int 98]),
      ("C99", [], .op "=" [.name "x", .int 99]),
      ("C100", [], .op "=" [.name "x", .int 100]),
      ("C101", [], .op "=" [.name "x", .int 101]),
      ("C102", [], .op "=" [.name "x", .int 102]),
      ("C103", [], .op "=" [.name "x", .int 103]),
      ("C104", [], .op "=" [.name "x", .int 104]),
      ("Chunked", [], .op "=>" [.name "LibOne", .op "=" [.name "x", .int 0]])] }

def mods : List Module := [
  { name := "ChunkBigLib", extends_ := ["Naturals"], consts := [], vars := ["x"],
    arities := [], locals := [], declAt := [("x", 0)],
    instances := [],
    assumes := [],
    defs := [
      ("LibBig", [], .op ">=" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.name "x", .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .int 0]),
      ("LibOne", [], .op "=" [.name "x", .int 0])] }]

/-- The constants, of the module and those it extends. -/
def cnames : List _root_.String := []

/-- The operator constants, of the module and those it extends. -/
def onames : List _root_.String := []

/-- The constants, each `c`'s value or operator of values. -/
noncomputable def κ {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.constsScope cnames onames c

/-- What `e` means in the module as written. -/
noncomputable def sem {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Exp U :=
  M.modSem mods (mods.length + 1) m (κ M c) e

/-- The definitions of the module and of those it extends, in order. -/
def D : List (_root_.String × List _root_.String × Expr) := flatPlain mods (mods.length + 1) m

/-- Each expression: a plain module means each as its definitions do. -/
def ok (e : Expr) : Bool := true

/-- The scope they make. -/
noncomputable def S {U : Type} (M : Model U) (c : Consts U) : Scope U :=
  M.scopeOf (κ M c ++ M.preludeScope) D

/-- Each definition uses only what is defined before it, and no name twice:
checked once, as each lemma below needs both. -/
theorem D_later_109 : laterUses? (D.drop 109) = true := by decide +kernel
theorem D_later_108 : laterUses? (D.drop 108) = true := laterUses?_at (by decide +kernel) D_later_109
theorem D_later_107 : laterUses? (D.drop 107) = true := laterUses?_at (by decide +kernel) D_later_108
theorem D_later_106 : laterUses? (D.drop 106) = true := laterUses?_at (by decide +kernel) D_later_107
theorem D_later_105 : laterUses? (D.drop 105) = true := laterUses?_at (by decide +kernel) D_later_106
theorem D_later_104 : laterUses? (D.drop 104) = true := laterUses?_at (by decide +kernel) D_later_105
theorem D_later_103 : laterUses? (D.drop 103) = true := laterUses?_at (by decide +kernel) D_later_104
theorem D_later_102 : laterUses? (D.drop 102) = true := laterUses?_at (by decide +kernel) D_later_103
theorem D_later_101 : laterUses? (D.drop 101) = true := laterUses?_at (by decide +kernel) D_later_102
theorem D_later_100 : laterUses? (D.drop 100) = true := laterUses?_at (by decide +kernel) D_later_101
theorem D_later_99 : laterUses? (D.drop 99) = true := laterUses?_at (by decide +kernel) D_later_100
theorem D_later_98 : laterUses? (D.drop 98) = true := laterUses?_at (by decide +kernel) D_later_99
theorem D_later_97 : laterUses? (D.drop 97) = true := laterUses?_at (by decide +kernel) D_later_98
theorem D_later_96 : laterUses? (D.drop 96) = true := laterUses?_at (by decide +kernel) D_later_97
theorem D_later_95 : laterUses? (D.drop 95) = true := laterUses?_at (by decide +kernel) D_later_96
theorem D_later_94 : laterUses? (D.drop 94) = true := laterUses?_at (by decide +kernel) D_later_95
theorem D_later_93 : laterUses? (D.drop 93) = true := laterUses?_at (by decide +kernel) D_later_94
theorem D_later_92 : laterUses? (D.drop 92) = true := laterUses?_at (by decide +kernel) D_later_93
theorem D_later_91 : laterUses? (D.drop 91) = true := laterUses?_at (by decide +kernel) D_later_92
theorem D_later_90 : laterUses? (D.drop 90) = true := laterUses?_at (by decide +kernel) D_later_91
theorem D_later_89 : laterUses? (D.drop 89) = true := laterUses?_at (by decide +kernel) D_later_90
theorem D_later_88 : laterUses? (D.drop 88) = true := laterUses?_at (by decide +kernel) D_later_89
theorem D_later_87 : laterUses? (D.drop 87) = true := laterUses?_at (by decide +kernel) D_later_88
theorem D_later_86 : laterUses? (D.drop 86) = true := laterUses?_at (by decide +kernel) D_later_87
theorem D_later_85 : laterUses? (D.drop 85) = true := laterUses?_at (by decide +kernel) D_later_86
theorem D_later_84 : laterUses? (D.drop 84) = true := laterUses?_at (by decide +kernel) D_later_85
theorem D_later_83 : laterUses? (D.drop 83) = true := laterUses?_at (by decide +kernel) D_later_84
theorem D_later_82 : laterUses? (D.drop 82) = true := laterUses?_at (by decide +kernel) D_later_83
theorem D_later_81 : laterUses? (D.drop 81) = true := laterUses?_at (by decide +kernel) D_later_82
theorem D_later_80 : laterUses? (D.drop 80) = true := laterUses?_at (by decide +kernel) D_later_81
theorem D_later_79 : laterUses? (D.drop 79) = true := laterUses?_at (by decide +kernel) D_later_80
theorem D_later_78 : laterUses? (D.drop 78) = true := laterUses?_at (by decide +kernel) D_later_79
theorem D_later_77 : laterUses? (D.drop 77) = true := laterUses?_at (by decide +kernel) D_later_78
theorem D_later_76 : laterUses? (D.drop 76) = true := laterUses?_at (by decide +kernel) D_later_77
theorem D_later_75 : laterUses? (D.drop 75) = true := laterUses?_at (by decide +kernel) D_later_76
theorem D_later_74 : laterUses? (D.drop 74) = true := laterUses?_at (by decide +kernel) D_later_75
theorem D_later_73 : laterUses? (D.drop 73) = true := laterUses?_at (by decide +kernel) D_later_74
theorem D_later_72 : laterUses? (D.drop 72) = true := laterUses?_at (by decide +kernel) D_later_73
theorem D_later_71 : laterUses? (D.drop 71) = true := laterUses?_at (by decide +kernel) D_later_72
theorem D_later_70 : laterUses? (D.drop 70) = true := laterUses?_at (by decide +kernel) D_later_71
theorem D_later_69 : laterUses? (D.drop 69) = true := laterUses?_at (by decide +kernel) D_later_70
theorem D_later_68 : laterUses? (D.drop 68) = true := laterUses?_at (by decide +kernel) D_later_69
theorem D_later_67 : laterUses? (D.drop 67) = true := laterUses?_at (by decide +kernel) D_later_68
theorem D_later_66 : laterUses? (D.drop 66) = true := laterUses?_at (by decide +kernel) D_later_67
theorem D_later_65 : laterUses? (D.drop 65) = true := laterUses?_at (by decide +kernel) D_later_66
theorem D_later_64 : laterUses? (D.drop 64) = true := laterUses?_at (by decide +kernel) D_later_65
theorem D_later_63 : laterUses? (D.drop 63) = true := laterUses?_at (by decide +kernel) D_later_64
theorem D_later_62 : laterUses? (D.drop 62) = true := laterUses?_at (by decide +kernel) D_later_63
theorem D_later_61 : laterUses? (D.drop 61) = true := laterUses?_at (by decide +kernel) D_later_62
theorem D_later_60 : laterUses? (D.drop 60) = true := laterUses?_at (by decide +kernel) D_later_61
theorem D_later_59 : laterUses? (D.drop 59) = true := laterUses?_at (by decide +kernel) D_later_60
theorem D_later_58 : laterUses? (D.drop 58) = true := laterUses?_at (by decide +kernel) D_later_59
theorem D_later_57 : laterUses? (D.drop 57) = true := laterUses?_at (by decide +kernel) D_later_58
theorem D_later_56 : laterUses? (D.drop 56) = true := laterUses?_at (by decide +kernel) D_later_57
theorem D_later_55 : laterUses? (D.drop 55) = true := laterUses?_at (by decide +kernel) D_later_56
theorem D_later_54 : laterUses? (D.drop 54) = true := laterUses?_at (by decide +kernel) D_later_55
theorem D_later_53 : laterUses? (D.drop 53) = true := laterUses?_at (by decide +kernel) D_later_54
theorem D_later_52 : laterUses? (D.drop 52) = true := laterUses?_at (by decide +kernel) D_later_53
theorem D_later_51 : laterUses? (D.drop 51) = true := laterUses?_at (by decide +kernel) D_later_52
theorem D_later_50 : laterUses? (D.drop 50) = true := laterUses?_at (by decide +kernel) D_later_51
theorem D_later_49 : laterUses? (D.drop 49) = true := laterUses?_at (by decide +kernel) D_later_50
theorem D_later_48 : laterUses? (D.drop 48) = true := laterUses?_at (by decide +kernel) D_later_49
theorem D_later_47 : laterUses? (D.drop 47) = true := laterUses?_at (by decide +kernel) D_later_48
theorem D_later_46 : laterUses? (D.drop 46) = true := laterUses?_at (by decide +kernel) D_later_47
theorem D_later_45 : laterUses? (D.drop 45) = true := laterUses?_at (by decide +kernel) D_later_46
theorem D_later_44 : laterUses? (D.drop 44) = true := laterUses?_at (by decide +kernel) D_later_45
theorem D_later_43 : laterUses? (D.drop 43) = true := laterUses?_at (by decide +kernel) D_later_44
theorem D_later_42 : laterUses? (D.drop 42) = true := laterUses?_at (by decide +kernel) D_later_43
theorem D_later_41 : laterUses? (D.drop 41) = true := laterUses?_at (by decide +kernel) D_later_42
theorem D_later_40 : laterUses? (D.drop 40) = true := laterUses?_at (by decide +kernel) D_later_41
theorem D_later_39 : laterUses? (D.drop 39) = true := laterUses?_at (by decide +kernel) D_later_40
theorem D_later_38 : laterUses? (D.drop 38) = true := laterUses?_at (by decide +kernel) D_later_39
theorem D_later_37 : laterUses? (D.drop 37) = true := laterUses?_at (by decide +kernel) D_later_38
theorem D_later_36 : laterUses? (D.drop 36) = true := laterUses?_at (by decide +kernel) D_later_37
theorem D_later_35 : laterUses? (D.drop 35) = true := laterUses?_at (by decide +kernel) D_later_36
theorem D_later_34 : laterUses? (D.drop 34) = true := laterUses?_at (by decide +kernel) D_later_35
theorem D_later_33 : laterUses? (D.drop 33) = true := laterUses?_at (by decide +kernel) D_later_34
theorem D_later_32 : laterUses? (D.drop 32) = true := laterUses?_at (by decide +kernel) D_later_33
theorem D_later_31 : laterUses? (D.drop 31) = true := laterUses?_at (by decide +kernel) D_later_32
theorem D_later_30 : laterUses? (D.drop 30) = true := laterUses?_at (by decide +kernel) D_later_31
theorem D_later_29 : laterUses? (D.drop 29) = true := laterUses?_at (by decide +kernel) D_later_30
theorem D_later_28 : laterUses? (D.drop 28) = true := laterUses?_at (by decide +kernel) D_later_29
theorem D_later_27 : laterUses? (D.drop 27) = true := laterUses?_at (by decide +kernel) D_later_28
theorem D_later_26 : laterUses? (D.drop 26) = true := laterUses?_at (by decide +kernel) D_later_27
theorem D_later_25 : laterUses? (D.drop 25) = true := laterUses?_at (by decide +kernel) D_later_26
theorem D_later_24 : laterUses? (D.drop 24) = true := laterUses?_at (by decide +kernel) D_later_25
theorem D_later_23 : laterUses? (D.drop 23) = true := laterUses?_at (by decide +kernel) D_later_24
theorem D_later_22 : laterUses? (D.drop 22) = true := laterUses?_at (by decide +kernel) D_later_23
theorem D_later_21 : laterUses? (D.drop 21) = true := laterUses?_at (by decide +kernel) D_later_22
theorem D_later_20 : laterUses? (D.drop 20) = true := laterUses?_at (by decide +kernel) D_later_21
theorem D_later_19 : laterUses? (D.drop 19) = true := laterUses?_at (by decide +kernel) D_later_20
theorem D_later_18 : laterUses? (D.drop 18) = true := laterUses?_at (by decide +kernel) D_later_19
theorem D_later_17 : laterUses? (D.drop 17) = true := laterUses?_at (by decide +kernel) D_later_18
theorem D_later_16 : laterUses? (D.drop 16) = true := laterUses?_at (by decide +kernel) D_later_17
theorem D_later_15 : laterUses? (D.drop 15) = true := laterUses?_at (by decide +kernel) D_later_16
theorem D_later_14 : laterUses? (D.drop 14) = true := laterUses?_at (by decide +kernel) D_later_15
theorem D_later_13 : laterUses? (D.drop 13) = true := laterUses?_at (by decide +kernel) D_later_14
theorem D_later_12 : laterUses? (D.drop 12) = true := laterUses?_at (by decide +kernel) D_later_13
theorem D_later_11 : laterUses? (D.drop 11) = true := laterUses?_at (by decide +kernel) D_later_12
theorem D_later_10 : laterUses? (D.drop 10) = true := laterUses?_at (by decide +kernel) D_later_11
theorem D_later_9 : laterUses? (D.drop 9) = true := laterUses?_at (by decide +kernel) D_later_10
theorem D_later_8 : laterUses? (D.drop 8) = true := laterUses?_at (by decide +kernel) D_later_9
theorem D_later_7 : laterUses? (D.drop 7) = true := laterUses?_at (by decide +kernel) D_later_8
theorem D_later_6 : laterUses? (D.drop 6) = true := laterUses?_at (by decide +kernel) D_later_7
theorem D_later_5 : laterUses? (D.drop 5) = true := laterUses?_at (by decide +kernel) D_later_6
theorem D_later_4 : laterUses? (D.drop 4) = true := laterUses?_at (by decide +kernel) D_later_5
theorem D_later_3 : laterUses? (D.drop 3) = true := laterUses?_at (by decide +kernel) D_later_4
theorem DL_2_142 : ((laterNames D 2).drop 142).all (laterName? D 2) = true := by decide +kernel
theorem DL_2_71 : ((laterNames D 2).drop 71).all (laterName? D 2) = true := all_take (c := 71) (by decide +kernel) DL_2_142
theorem DL_2_0 : ((laterNames D 2).drop 0).all (laterName? D 2) = true := all_take (c := 71) (by decide +kernel) DL_2_71
theorem D_later_2 : laterUses? (D.drop 2) = true :=
  laterUses?_at (laterAt?_of (by decide +kernel) (by simpa only [List.drop_zero] using DL_2_0)) D_later_3
theorem D_later_1 : laterUses? (D.drop 1) = true := laterUses?_at (by decide +kernel) D_later_2
theorem DL_0_142 : ((laterNames D 0).drop 142).all (laterName? D 0) = true := by decide +kernel
theorem DL_0_71 : ((laterNames D 0).drop 71).all (laterName? D 0) = true := all_take (c := 71) (by decide +kernel) DL_0_142
theorem DL_0_0 : ((laterNames D 0).drop 0).all (laterName? D 0) = true := all_take (c := 71) (by decide +kernel) DL_0_71
theorem D_later_0 : laterUses? (D.drop 0) = true :=
  laterUses?_at (laterAt?_of (by decide +kernel) (by simpa only [List.drop_zero] using DL_0_0)) D_later_1

theorem D_later : Later D := laterUses?_sound D_later_0

theorem D_nodup : (D.map (·.1)).Nodup := nodup_of_keys (by decide +kernel)

-- each check a theorem of its own, so the kernel's cache of one is not the next's
theorem plain_ok : plain? mods (mods.length + 1) m = true := by kdecide

/-- The modules `m` extends, each with the depth `scopedFast?` reaches it at. -/
def scopedL : List (_root_.Nat × _root_.String) := [(1, "ChunkBigLib")]

def SF_0 : List _root_.String := ["TopBig", "C0", "C1", "C2", "C3", "C4", "C5", "C6", "C7", "C8", "C9", "C10", "C11", "C12", "C13", "C14", "C15", "C16", "C17", "C18", "C19", "C20", "C21", "C22", "C23", "C24", "C25", "C26", "C27", "C28", "C29", "C30", "C31", "C32", "C33", "C34", "C35", "C36", "C37", "C38", "C39", "C40", "C41", "C42", "C43", "C44", "C45", "C46", "C47", "C48", "C49", "C50", "C51", "C52", "C53", "C54", "C55", "C56", "C57", "C58", "C59", "C60", "C61", "C62", "C63", "C64", "C65", "C66", "C67", "C68", "C69", "C70", "C71", "C72", "C73", "C74", "C75", "C76", "C77", "C78", "C79", "C80", "C81", "C82", "C83", "C84", "C85", "C86", "C87", "C88", "C89", "C90", "C91", "C92", "C93", "C94", "C95", "C96", "C97", "C98", "C99", "C100", "C101", "C102", "C103", "C104", "Chunked"]

theorem SF_0_eq : scopedFresh ((flatPlain mods (mods.length + 1) m).map (·.1)) (modOwn mods 1 "ChunkBigLib") = SF_0 := by decide +kernel
theorem SB_0_2 : ((modDefs mods "ChunkBigLib").drop 2).all (scopedDef? SF_0) = true := by decide +kernel
theorem SA_0_1 : ((modDefs mods "ChunkBigLib")[1]?).all (scopedDef? SF_0) = true := by decide +kernel
theorem SB_0_1 : ((modDefs mods "ChunkBigLib").drop 1).all (scopedDef? SF_0) = true := all_at SA_0_1 SB_0_2
theorem SC_0_0_142 : (SF_0.drop 142).all (fun y => ((modDefs mods "ChunkBigLib")[0]?).all fun q => !mentions? y q.2.2) = true := by decide +kernel
theorem SC_0_0_71 : (SF_0.drop 71).all (fun y => ((modDefs mods "ChunkBigLib")[0]?).all fun q => !mentions? y q.2.2) = true := all_take (c := 71) (by decide +kernel) SC_0_0_142
theorem SC_0_0_0 : (SF_0.drop 0).all (fun y => ((modDefs mods "ChunkBigLib")[0]?).all fun q => !mentions? y q.2.2) = true := all_take (c := 71) (by decide +kernel) SC_0_0_71
theorem SA_0_0 : ((modDefs mods "ChunkBigLib")[0]?).all (scopedDef? SF_0) = true :=
  scopedDef?_of (by simpa only [List.drop_zero] using SC_0_0_0)
theorem SB_0_0 : ((modDefs mods "ChunkBigLib").drop 0).all (scopedDef? SF_0) = true := all_at SA_0_0 SB_0_1
theorem SN_0 : ScopedIn mods ((flatPlain mods (mods.length + 1) m).map (·.1)) (scopedL.drop 0) :=
  scopedIn_at (n := 0) (x := "ChunkBigLib") (by decide +kernel) SF_0_eq SB_0_0 (by decide +kernel) (scopedIn_drop (by decide +kernel))

theorem scoped_ok : scopedFast? mods ((flatPlain mods (mods.length + 1) m).map (·.1)) (mods.length + 1) m = true :=
  scopedFast?_of_kids (L := scopedL) (by decide +kernel) (by decide +kernel) SN_0

set_option maxHeartbeats 4000000 in
/-- The module as written means what its definitions do. -/
theorem sem_eq {U : Type} (M : Model U) (c : Consts U) (e : Expr) (he : ok e = true) :
    sem M c e = M.den (S M c) e := by
  rw [sem, M.modSem_flat (plain?_sound plain_ok) D_nodup (scoped?_sound (by rw [scoped?_fast]; exact scoped_ok))
    D_later, show flatPlain mods (mods.length + 1) m = D from rfl, Model.sem, scopeRec_flat D_later]
  rfl

/-- LibBig == x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x >= 0 -/
theorem «lookup_LibBig» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LibBig" = some (.exp (M.den (S M c) (.op ">=" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.name "x", .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .int 0]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 0) rfl)
    (by decide +kernel)

/-- LibOne == x = 0 -/
theorem «lookup_LibOne» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "LibOne" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 0]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 1) rfl)
    (by decide +kernel)

/-- TopBig == x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x + x >= 1 -/
theorem «lookup_TopBig» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "TopBig" = some (.exp (M.den (S M c) (.op ">=" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.op "+" [.name "x", .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .name "x"], .int 1]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 2) rfl)
    (by decide +kernel)

/-- C0 == x = 0 -/
theorem «lookup_C0» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C0" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 0]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 3) rfl)
    (by decide +kernel)

/-- C1 == x = 1 -/
theorem «lookup_C1» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C1" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 1]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 4) rfl)
    (by decide +kernel)

/-- C2 == x = 2 -/
theorem «lookup_C2» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C2" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 2]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 5) rfl)
    (by decide +kernel)

/-- C3 == x = 3 -/
theorem «lookup_C3» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C3" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 3]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 6) rfl)
    (by decide +kernel)

/-- C4 == x = 4 -/
theorem «lookup_C4» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C4" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 4]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 7) rfl)
    (by decide +kernel)

/-- C5 == x = 5 -/
theorem «lookup_C5» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C5" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 5]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 8) rfl)
    (by decide +kernel)

/-- C6 == x = 6 -/
theorem «lookup_C6» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C6" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 6]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 9) rfl)
    (by decide +kernel)

/-- C7 == x = 7 -/
theorem «lookup_C7» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C7" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 7]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 10) rfl)
    (by decide +kernel)

/-- C8 == x = 8 -/
theorem «lookup_C8» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C8" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 8]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 11) rfl)
    (by decide +kernel)

/-- C9 == x = 9 -/
theorem «lookup_C9» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C9" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 9]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 12) rfl)
    (by decide +kernel)

/-- C10 == x = 10 -/
theorem «lookup_C10» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C10" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 10]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 13) rfl)
    (by decide +kernel)

/-- C11 == x = 11 -/
theorem «lookup_C11» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C11" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 11]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 14) rfl)
    (by decide +kernel)

/-- C12 == x = 12 -/
theorem «lookup_C12» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C12" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 12]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 15) rfl)
    (by decide +kernel)

/-- C13 == x = 13 -/
theorem «lookup_C13» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C13" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 13]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 16) rfl)
    (by decide +kernel)

/-- C14 == x = 14 -/
theorem «lookup_C14» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C14" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 14]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 17) rfl)
    (by decide +kernel)

/-- C15 == x = 15 -/
theorem «lookup_C15» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C15" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 15]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 18) rfl)
    (by decide +kernel)

/-- C16 == x = 16 -/
theorem «lookup_C16» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C16" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 16]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 19) rfl)
    (by decide +kernel)

/-- C17 == x = 17 -/
theorem «lookup_C17» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C17" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 17]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 20) rfl)
    (by decide +kernel)

/-- C18 == x = 18 -/
theorem «lookup_C18» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C18" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 18]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 21) rfl)
    (by decide +kernel)

/-- C19 == x = 19 -/
theorem «lookup_C19» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C19" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 19]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 22) rfl)
    (by decide +kernel)

/-- C20 == x = 20 -/
theorem «lookup_C20» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C20" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 20]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 23) rfl)
    (by decide +kernel)

/-- C21 == x = 21 -/
theorem «lookup_C21» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C21" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 21]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 24) rfl)
    (by decide +kernel)

/-- C22 == x = 22 -/
theorem «lookup_C22» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C22" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 22]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 25) rfl)
    (by decide +kernel)

/-- C23 == x = 23 -/
theorem «lookup_C23» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C23" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 23]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 26) rfl)
    (by decide +kernel)

/-- C24 == x = 24 -/
theorem «lookup_C24» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C24" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 24]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 27) rfl)
    (by decide +kernel)

/-- C25 == x = 25 -/
theorem «lookup_C25» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C25" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 25]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 28) rfl)
    (by decide +kernel)

/-- C26 == x = 26 -/
theorem «lookup_C26» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C26" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 26]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 29) rfl)
    (by decide +kernel)

/-- C27 == x = 27 -/
theorem «lookup_C27» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C27" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 27]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 30) rfl)
    (by decide +kernel)

/-- C28 == x = 28 -/
theorem «lookup_C28» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C28" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 28]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 31) rfl)
    (by decide +kernel)

/-- C29 == x = 29 -/
theorem «lookup_C29» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C29" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 29]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 32) rfl)
    (by decide +kernel)

/-- C30 == x = 30 -/
theorem «lookup_C30» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C30" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 30]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 33) rfl)
    (by decide +kernel)

/-- C31 == x = 31 -/
theorem «lookup_C31» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C31" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 31]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 34) rfl)
    (by decide +kernel)

/-- C32 == x = 32 -/
theorem «lookup_C32» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C32" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 32]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 35) rfl)
    (by decide +kernel)

/-- C33 == x = 33 -/
theorem «lookup_C33» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C33" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 33]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 36) rfl)
    (by decide +kernel)

/-- C34 == x = 34 -/
theorem «lookup_C34» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C34" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 34]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 37) rfl)
    (by decide +kernel)

/-- C35 == x = 35 -/
theorem «lookup_C35» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C35" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 35]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 38) rfl)
    (by decide +kernel)

/-- C36 == x = 36 -/
theorem «lookup_C36» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C36" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 36]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 39) rfl)
    (by decide +kernel)

/-- C37 == x = 37 -/
theorem «lookup_C37» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C37" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 37]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 40) rfl)
    (by decide +kernel)

/-- C38 == x = 38 -/
theorem «lookup_C38» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C38" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 38]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 41) rfl)
    (by decide +kernel)

/-- C39 == x = 39 -/
theorem «lookup_C39» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C39" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 39]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 42) rfl)
    (by decide +kernel)

/-- C40 == x = 40 -/
theorem «lookup_C40» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C40" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 40]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 43) rfl)
    (by decide +kernel)

/-- C41 == x = 41 -/
theorem «lookup_C41» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C41" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 41]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 44) rfl)
    (by decide +kernel)

/-- C42 == x = 42 -/
theorem «lookup_C42» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C42" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 42]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 45) rfl)
    (by decide +kernel)

/-- C43 == x = 43 -/
theorem «lookup_C43» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C43" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 43]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 46) rfl)
    (by decide +kernel)

/-- C44 == x = 44 -/
theorem «lookup_C44» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C44" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 44]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 47) rfl)
    (by decide +kernel)

/-- C45 == x = 45 -/
theorem «lookup_C45» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C45" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 45]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 48) rfl)
    (by decide +kernel)

/-- C46 == x = 46 -/
theorem «lookup_C46» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C46" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 46]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 49) rfl)
    (by decide +kernel)

/-- C47 == x = 47 -/
theorem «lookup_C47» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C47" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 47]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 50) rfl)
    (by decide +kernel)

/-- C48 == x = 48 -/
theorem «lookup_C48» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C48" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 48]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 51) rfl)
    (by decide +kernel)

/-- C49 == x = 49 -/
theorem «lookup_C49» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C49" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 49]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 52) rfl)
    (by decide +kernel)

/-- C50 == x = 50 -/
theorem «lookup_C50» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C50" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 50]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 53) rfl)
    (by decide +kernel)

/-- C51 == x = 51 -/
theorem «lookup_C51» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C51" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 51]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 54) rfl)
    (by decide +kernel)

/-- C52 == x = 52 -/
theorem «lookup_C52» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C52" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 52]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 55) rfl)
    (by decide +kernel)

/-- C53 == x = 53 -/
theorem «lookup_C53» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C53" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 53]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 56) rfl)
    (by decide +kernel)

/-- C54 == x = 54 -/
theorem «lookup_C54» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C54" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 54]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 57) rfl)
    (by decide +kernel)

/-- C55 == x = 55 -/
theorem «lookup_C55» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C55" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 55]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 58) rfl)
    (by decide +kernel)

/-- C56 == x = 56 -/
theorem «lookup_C56» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C56" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 56]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 59) rfl)
    (by decide +kernel)

/-- C57 == x = 57 -/
theorem «lookup_C57» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C57" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 57]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 60) rfl)
    (by decide +kernel)

/-- C58 == x = 58 -/
theorem «lookup_C58» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C58" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 58]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 61) rfl)
    (by decide +kernel)

/-- C59 == x = 59 -/
theorem «lookup_C59» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C59" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 59]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 62) rfl)
    (by decide +kernel)

/-- C60 == x = 60 -/
theorem «lookup_C60» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C60" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 60]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 63) rfl)
    (by decide +kernel)

/-- C61 == x = 61 -/
theorem «lookup_C61» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C61" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 61]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 64) rfl)
    (by decide +kernel)

/-- C62 == x = 62 -/
theorem «lookup_C62» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C62" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 62]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 65) rfl)
    (by decide +kernel)

/-- C63 == x = 63 -/
theorem «lookup_C63» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C63" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 63]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 66) rfl)
    (by decide +kernel)

/-- C64 == x = 64 -/
theorem «lookup_C64» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C64" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 64]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 67) rfl)
    (by decide +kernel)

/-- C65 == x = 65 -/
theorem «lookup_C65» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C65" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 65]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 68) rfl)
    (by decide +kernel)

/-- C66 == x = 66 -/
theorem «lookup_C66» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C66" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 66]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 69) rfl)
    (by decide +kernel)

/-- C67 == x = 67 -/
theorem «lookup_C67» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C67" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 67]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 70) rfl)
    (by decide +kernel)

/-- C68 == x = 68 -/
theorem «lookup_C68» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C68" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 68]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 71) rfl)
    (by decide +kernel)

/-- C69 == x = 69 -/
theorem «lookup_C69» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C69" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 69]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 72) rfl)
    (by decide +kernel)

/-- C70 == x = 70 -/
theorem «lookup_C70» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C70" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 70]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 73) rfl)
    (by decide +kernel)

/-- C71 == x = 71 -/
theorem «lookup_C71» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C71" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 71]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 74) rfl)
    (by decide +kernel)

/-- C72 == x = 72 -/
theorem «lookup_C72» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C72" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 72]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 75) rfl)
    (by decide +kernel)

/-- C73 == x = 73 -/
theorem «lookup_C73» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C73" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 73]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 76) rfl)
    (by decide +kernel)

/-- C74 == x = 74 -/
theorem «lookup_C74» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C74" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 74]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 77) rfl)
    (by decide +kernel)

/-- C75 == x = 75 -/
theorem «lookup_C75» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C75" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 75]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 78) rfl)
    (by decide +kernel)

/-- C76 == x = 76 -/
theorem «lookup_C76» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C76" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 76]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 79) rfl)
    (by decide +kernel)

/-- C77 == x = 77 -/
theorem «lookup_C77» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C77" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 77]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 80) rfl)
    (by decide +kernel)

/-- C78 == x = 78 -/
theorem «lookup_C78» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C78" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 78]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 81) rfl)
    (by decide +kernel)

/-- C79 == x = 79 -/
theorem «lookup_C79» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C79" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 79]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 82) rfl)
    (by decide +kernel)

/-- C80 == x = 80 -/
theorem «lookup_C80» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C80" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 80]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 83) rfl)
    (by decide +kernel)

/-- C81 == x = 81 -/
theorem «lookup_C81» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C81" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 81]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 84) rfl)
    (by decide +kernel)

/-- C82 == x = 82 -/
theorem «lookup_C82» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C82" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 82]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 85) rfl)
    (by decide +kernel)

/-- C83 == x = 83 -/
theorem «lookup_C83» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C83" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 83]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 86) rfl)
    (by decide +kernel)

/-- C84 == x = 84 -/
theorem «lookup_C84» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C84" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 84]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 87) rfl)
    (by decide +kernel)

/-- C85 == x = 85 -/
theorem «lookup_C85» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C85" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 85]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 88) rfl)
    (by decide +kernel)

/-- C86 == x = 86 -/
theorem «lookup_C86» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C86" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 86]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 89) rfl)
    (by decide +kernel)

/-- C87 == x = 87 -/
theorem «lookup_C87» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C87" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 87]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 90) rfl)
    (by decide +kernel)

/-- C88 == x = 88 -/
theorem «lookup_C88» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C88" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 88]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 91) rfl)
    (by decide +kernel)

/-- C89 == x = 89 -/
theorem «lookup_C89» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C89" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 89]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 92) rfl)
    (by decide +kernel)

/-- C90 == x = 90 -/
theorem «lookup_C90» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C90" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 90]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 93) rfl)
    (by decide +kernel)

/-- C91 == x = 91 -/
theorem «lookup_C91» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C91" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 91]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 94) rfl)
    (by decide +kernel)

/-- C92 == x = 92 -/
theorem «lookup_C92» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C92" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 92]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 95) rfl)
    (by decide +kernel)

/-- C93 == x = 93 -/
theorem «lookup_C93» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C93" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 93]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 96) rfl)
    (by decide +kernel)

/-- C94 == x = 94 -/
theorem «lookup_C94» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C94" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 94]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 97) rfl)
    (by decide +kernel)

/-- C95 == x = 95 -/
theorem «lookup_C95» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C95" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 95]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 98) rfl)
    (by decide +kernel)

/-- C96 == x = 96 -/
theorem «lookup_C96» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C96" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 96]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 99) rfl)
    (by decide +kernel)

/-- C97 == x = 97 -/
theorem «lookup_C97» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C97" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 97]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 100) rfl)
    (by decide +kernel)

/-- C98 == x = 98 -/
theorem «lookup_C98» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C98" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 98]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 101) rfl)
    (by decide +kernel)

/-- C99 == x = 99 -/
theorem «lookup_C99» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C99" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 99]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 102) rfl)
    (by decide +kernel)

/-- C100 == x = 100 -/
theorem «lookup_C100» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C100" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 100]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 103) rfl)
    (by decide +kernel)

/-- C101 == x = 101 -/
theorem «lookup_C101» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C101" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 101]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 104) rfl)
    (by decide +kernel)

/-- C102 == x = 102 -/
theorem «lookup_C102» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C102" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 102]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 105) rfl)
    (by decide +kernel)

/-- C103 == x = 103 -/
theorem «lookup_C103» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C103" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 103]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 106) rfl)
    (by decide +kernel)

/-- C104 == x = 104 -/
theorem «lookup_C104» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "C104" = some (.exp (M.den (S M c) (.op "=" [.name "x", .int 104]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 107) rfl)
    (by decide +kernel)

/-- Chunked == LibOne => x = 0 -/
theorem «lookup_Chunked» {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "Chunked" = some (.exp (M.den (S M c) (.op "=>" [.name "LibOne", .op "=" [.name "x", .int 0]]))) :=
  lookup_flat (D := D) (ps := []) D_later D_nodup (List.mem_of_getElem? (i := 108) rfl)
    (by decide +kernel)


/-- A name neither the module defines, nor a constant, nor the prelude:
a variable, or an operator TLAPS has. -/
theorem S_none {U : Type} (M : Model U) (c : Consts U) (x : _root_.String)
    (h : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains x = false) : (S M c).lookup x = none :=
  constsScope_none h

/-- `e` holds of every two states, in the module's definitions. -/
def Valid {U : Type} (M : Model U) (c : Consts U) (e : Expr) : Prop :=
  ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t })

/-- The assumptions hold. -/
def Assumed {U : Type} (M : Model U) (c : Consts U) : Prop :=
  True

/-- INV1: `Init /\ [][Next]_v => []P` of an invariant `Inv` of `Init`
and of `[Next]_v` that gives `P`, `Inv` a state predicate. -/
theorem inv1 {U : Type} (M : Model U) (c : Consts U) {i n v p : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, Inv]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h3 : Valid M c (.op "=>" [Inv, p])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      ∀ k, M.holds (M.den (S M c) p (stepAt b k)) := by
  intro b h0 hb k
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact inv_rule_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) b h0 hb k

/-- Refinement: `Init /\\ [][N]_v => AInit /\\ [][AN]_w` of an
invariant `Inv` under which `[N]_v`'s steps are `[AN]_w`'s. -/
theorem refine {U : Type} (M : Model U) (c : Consts U) {i n v ai an w : Expr} (Inv : Expr)
    (hI : stateOkR? D.reverse Inv = true) (h1 : Valid M c (.op "=>" [i, ai])) (h2 : Valid M c (.op "=>" [i, Inv]))
    (h3 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "'" [Inv]]))
    (h4 : Valid M c (.op "=>" [.op "/\\" [Inv, .op "[A]_" [n, v]], .op "[A]_" [an, w]])) :
    ∀ b, M.holds (M.den (S M c) i (stepAt b 0)) → (∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k))) →
      M.holds (M.den (S M c) ai (stepAt b 0)) ∧ ∀ k, M.holds (M.den (S M c) (.op "[A]_" [an, w]) (stepAt b k)) := by
  intro b h0 hb
  have hv : ∀ e, Valid M c e → ∀ s t, M.holds (M.den (S M c) e { cur := s, nxt := t }) :=
    fun e hv => hv
  have hs : ∀ o ∈ ["=>", "/\\", "'", "[A]_"], (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact refine_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hI)
    (hv _ h1) (hv _ h2) (hv _ h3) (hv _ h4) b h0 hb

/-- The progress rule of `<<A>>_v` taken where `P` holds from some state on,
`P` and `Q` state predicates. -/
theorem progress {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hfair : ∀ i, (∀ j, i ≤ j → M.holds (M.den (S M c) p (stepAt b j))) →
      ∃ j, i ≤ j ∧ M.holds (M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v] (stepAt b j))) :
    M.LeadsTo (M.den (S M c) p) (M.den (S M c) q) b := by
  have hs : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact progress_den (fun o ho => S_none M c o (hs o ho)) (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hP)
    (by unfold S; exact statePred_of_scope (constsScope_state _ _ _) hQ) h1 h2 b hb hfair

/-- `ENABLED <<A>>_v` of the module's definitions: the prelude's. -/
theorem den_enabled {U : Type} (M : Model U) (c : Consts U) (a v : Expr) :
    M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) =
      M.prim "ENABLED" [M.prim "<<A>>_" [M.den (S M c) a, M.den (S M c) v]] := by
  rw [den_prim1 (S_none M c _ (by decide +kernel)), den_prim2 (S_none M c _ (by decide +kernel))]

/-- WF1: `[][N]_v /\\ WF_v(A) => (P ~> Q)` of its three premises. -/
theorem wf1 {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (h3 : Valid M c (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hwf : M.WF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_wf (fun s t hp => by
    rw [← den_enabled]
    have h3 := h3 s t
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h3
    exact holds_imp.1 h3 hp) hwf)

/-- SF1, of `P => ENABLED <<A>>_v`. -/
theorem sf1 {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (h3 : Valid M c (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  wf1 M c hP hQ h1 h2 h3 b hb (sf_wf hsf)

/-- SF1: `[][N]_v /\\ SF_v(A) => (P ~> Q)`, its third premise
`P ~> ENABLED <<A>>_v`. -/
theorem sf1lt {U : Type} (M : Model U) (c : Consts U) {n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (h1 : Valid M c (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]]))
    (h2 : Valid M c (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]]))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : M.SF (M.den (S M c) a) (M.den (S M c) v) b)
    (h3 : ∀ k, M.holds (M.den (S M c) p (stepAt b k)) →
      ∃ j, k ≤ j ∧ M.holds (M.den (S M c) (.op "ENABLED" [.op "<<A>>_" [a, v]]) (stepAt b j))) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  progress M c hP hQ h1 h2 b hb (fair_sf (by rw [← den_enabled]; exact h3) hsf)

/-- WF1 of each `x \in s`: its premises of each, and a fairness condition of each. -/
theorem wf1a {U : Type} (M : Model U) (c : Consts U) {x : _root_.String} {s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hNv : x ∉ allNames (.op "[A]_" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]])))
    (h3 : Valid M c (.bind .all x s (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hwf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.WF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b := by
  have hs : ∀ o ∈ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"],
      (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains o = false := by
    decide +kernel
  exact wf1_all (fun o ho => S_none M c o (hs o ho)) hx
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hP x u)
    (fun u => by unfold S; exact statePred_cons_of_scope (constsScope_state _ _ _) hQ x u) hNv h1 h2 h3 b hb hwf

/-- SF1 of each `x \in s`. -/
theorem sf1a {U : Type} (M : Model U) (c : Consts U) {x : _root_.String} {s n v a p q : Expr}
    (hP : stateOkR? D.reverse p = true) (hQ : stateOkR? D.reverse q = true)
    (hx : x ∉ ["=>", "/\\", "\\/", "'", "[A]_", "<<A>>_", "ENABLED"])
    (hNv : x ∉ allNames (.op "[A]_" [n, v]))
    (h1 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "[A]_" [n, v]], .op "\\/" [.op "'" [p], .op "'" [q]]])))
    (h2 : Valid M c (.bind .all x s (.op "=>" [.op "/\\" [p, .op "<<A>>_" [.op "/\\" [n, a], v]], .op "'" [q]])))
    (h3 : Valid M c (.bind .all x s (.op "=>" [p, .op "ENABLED" [.op "<<A>>_" [a, v]]])))
    (b : _root_.Nat → _root_.String → U) (hb : ∀ k, M.holds (M.den (S M c) (.op "[A]_" [n, v]) (stepAt b k)))
    (hsf : ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.SF (M.den ((x, .exp fun _ => u) :: S M c) a) (M.den ((x, .exp fun _ => u) :: S M c) v) b) :
    ∀ u, (∀ m, M.holds (M.mem u (M.den (S M c) s m))) →
      M.LeadsTo (M.den ((x, .exp fun _ => u) :: S M c) p) (M.den ((x, .exp fun _ => u) :: S M c) q) b :=
  wf1a M c hP hQ hx hNv h1 h2 h3 b hb fun u hu => sf_wf (hsf u hu)

/-- `a => a`, of a context `hs`. -/
theorem self_imp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true) : Valid M c (closeE hs (.op "=>" [a, a])) :=
  fun _ _ => closeE_imp_self (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _

/-- `PICK xs : p`, of a context `hs`. -/
theorem pick {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (xs : List (_root_.String × Expr)) (p g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (hxs : (xs.all fun q => q.1 != "=>" && !(allNames g).contains q.1) = true)
    (h1 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .ex q.1 q.2 e) p)))
    (h2 : Valid M c (closeE hs (xs.foldr (fun q e => .bind .all q.1 q.2 e) (.op "=>" [p, g])))) :
    Valid M c (closeE hs g) :=
  fun s' t => closeE_pick (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) (fun q hq => by
    simpa using List.all_eq_true.1 hxs q hq) _ (h1 s' t) (h2 s' t)

/-- Modus ponens, of a context `hs`. -/
theorem mp {U : Type} (M : Model U) (c : Consts U) (hs : List Hyp) (a g : Expr)
    (hx : (hs.all fun | .new x _ => x != "=>" | .fact _ => true) = true)
    (h1 : Valid M c (closeE hs (.op "=>" [a, g]))) (h2 : Valid M c (closeE hs a)) : Valid M c (closeE hs g) :=
  fun s t => closeE_mp (S_none M c "=>" (by decide +kernel)) (fun x s hm => by
    have := List.all_eq_true.1 hx _ hm; simpa using this) _ (h1 s t) (h2 s t)

/-- `P => Q` gives `P ~> Q`. -/
theorem imp_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (h : Valid M c (.op "=>" [p, q])) (b : _root_.Nat → _root_.String → U) :
    ∀ k, M.holds (M.den (S M c) p (stepAt b k)) → ∃ j, k ≤ j ∧ M.holds (M.den (S M c) q (stepAt b j)) :=
  fun k hk => ⟨k, Nat.le_refl _, by
    have h := h (b k) (b (k + 1))
    rw [den_prim2 (S_none M c "=>" (by decide +kernel))] at h
    exact holds_imp.1 h hk⟩

/-- `P \\/ Q` of the module's definitions: the prelude's. -/
theorem or_lt {U : Type} (M : Model U) (c : Consts U) {p q : Expr}
    (hs : (D.map (·.1) ++ (cnames ++ onames) ++ prelude.map (·.1)).contains "\\/" = false) (b : _root_.Nat → _root_.String → U) (k : _root_.Nat)
    (h : M.holds (M.den (S M c) (.op "\\/" [p, q]) (stepAt b k))) :
    M.holds (M.den (S M c) p (stepAt b k)) ∨ M.holds (M.den (S M c) q (stepAt b k)) := by
  rw [den_prim2 (S_none M c _ hs)] at h
  exact holds_disj.1 h

/-- >= -/
theorem none_1 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup ">=" = none := S_none M c _ (by decide +kernel)

/-- + -/
theorem none_2 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "+" = none := S_none M c _ (by decide +kernel)

/-- x -/
theorem none_3 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "x" = none := S_none M c _ (by decide +kernel)

/-- = -/
theorem none_4 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=" = none := S_none M c _ (by decide +kernel)

/-- => -/
theorem none_5 {U : Type} (M : Model U) (c : Consts U) :
    (S M c).lookup "=>" = none := S_none M c _ (by decide +kernel)

/-- THEOREM LibOne => x = 0 -/
def claim_Chunked : Expr :=
  .op "=>" [.name "LibOne", .op "=" [.name "x", .int 0]]

/-- Unfolds the claims, TLAPS's operators, and the definitions whose
`lookup_X` it is given: the others stay as they are, as `DEF` has it. -/
syntax (name := unfoldDefs) "unfold_defs" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| unfold_defs [$ls,*] $[$loc]?) => do
    -- the names as data: a quotation that lists them nests one level for each,
    -- past `maxRecDepth` for a long proof's
    let ds ← #[`Valid, `Model.den, `Model.denList, `Model.denArgs, `List.lookup, `List.map, `String.reduceBEq, `ite_true, `ite_false, `prim_other, `actOps, `free_var, `free_Nat, `free_Int, `free_BOOLEAN, `free_STRING, `prim_prime, `prim_unchanged, `prim_box, `prim_angle, `prim_enabled, `prime_step, `Model.bindParams, `List.zip, `List.zipWith_cons_cons, `List.zipWith_nil_left, `List.zipWith_nil_right, `List.length_cons, `List.length_nil, `List.replicate_zero, `List.cons_append, `List.nil_append, `List.append_nil, `List.map_cons, `List.map_nil, `Nat.reduceAdd, `Nat.reduceSub, `Model.Arg.toExp, `Model.denUpdates, `List.foldl_cons, `List.foldl_nil, `claim_Chunked, `none_1, `none_2, `none_3, `none_4, `none_5, `tla_enum, `tla_tuple, `tla_product, `tla_if, `tla_not, `tla_conj, `tla_disj, `tla_imp, `tla_iff, `tla_eq, `tla_neq, `tla_mem, `tla_notin, `tla_subseteq, `tla_subset, `tla_supseteq, `tla_supset, `tla_cup, `tla_cap, `tla_setminus, `tla_SUBSET, `tla_UNION, `tla_DOMAIN, `tla_app, `tla_funcSet, `tla_oneArg, `tla_extend, `tla_Seq, `tla_Len, `tla_add, `tla_sub, `tla_mul, `tla_div, `tla_mod, `tla_neg, `tla_le, `tla_ge, `tla_lt, `tla_gt, `tla_intvl].mapM fun n =>
      `(Lean.Parser.Tactic.simpLemma| $(Lean.mkIdent n):ident)
    `(tactic| simp (config := { decide := true }) only [↓ Model.den_record, ↓ Model.den_recordSet, $ds,*, $ls,*] $[$loc]?)
#require_macro unfoldDefs

/-- A step's goal, and the steps it cites, unfolded (of the definitions
given) and closed by `grind`. -/
syntax "tla" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| tla [$ls,*]) => `(tactic| (unfold_defs [$ls,*] at *; tla_close h))

set_option maxHeartbeats 9000000 in
theorem Chunked {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Chunked { cur := s, nxt := t }) := by
  first | tla_bounded 2000000 (tla [«lookup_LibOne»]) | sorry

/-- Chunked, of its steps, in the module's definitions. -/
theorem Chunked_steps {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (M.den (S M c) claim_Chunked { cur := s, nxt := t }) :=
  (Chunked M c h hA)

/-- Chunked, in the module as written. -/
theorem Chunked_holds {U : Type} (M : Model U) (c : Consts U)
    (h : M.Axioms) (hA : Assumed M c) :
    ∀ s t, M.holds (sem M c claim_Chunked { cur := s, nxt := t }) := by
  rw [sem_eq M c claim_Chunked (by decide +kernel)]
  simpa only [atom_sat, box_sat, wf_sat, sf_sat, leadsTo_sat, and_sat] using Chunked_steps M c h hA

end ChunkBig
