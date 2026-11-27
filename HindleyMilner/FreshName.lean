def __freshNameFuel (names : List String) (idx : Nat) (fuel : Nat) : String :=
  let candidate := s!"x{idx}"
  match fuel with
  | 0 => candidate
  | fuel + 1 => if names.contains candidate then __freshNameFuel names (idx + 1) fuel else candidate

def freshName (names : List String) : String :=
  __freshNameFuel names 0 (names.length + 1)

theorem freshness (names : List String) : !(names.contains (freshName names)) := by
  sorry
