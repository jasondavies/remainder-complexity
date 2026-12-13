module

public import ShortGCD.Acceleration.Primitive
public import ShortGCD.Streaming.TwoPass

@[expose] public section

/-! # The gcd of an arbitrary nonempty stream in one or two passes
-/

namespace ShortGCD.Acceleration

/-- The same fixed register count works for all stream lengths.
If the first positive input is at most the final gcd times a number
of L bits, n inputs cost O(n + L / log(2 + L/n)) instructions. -/
theorem streaming_gcd : Streaming.FastGCD :=
  Streaming.of_binary primitive_counterexample

/-- With one rewind, L can be taken from the least positive input.
Both scans and all their reads are charged. -/
theorem two_pass_gcd : Streaming.TwoPass :=
  Streaming.two_pass primitive_counterexample

end ShortGCD.Acceleration
