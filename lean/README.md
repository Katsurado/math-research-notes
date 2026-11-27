# Checking the conformal prediction counterexample

The proofs use Lean 4.19.0 and its standard library. With that version of Lean available, run these commands from this directory.

```sh
lean NestedCounterexample.lean
lean Sharpness.lean
```

## What the finite check proves

The test point is fully observed. It has 56 equally likely feature and label states. Each calibration row has 112 equally likely feature, mask and label states. There are 99 independent calibration rows.

1. Compute the candidate lower and upper endpoint from each row, applying that row's mask to the test point.
2. Sort the lower and upper endpoints and select ranks 10 and 90.
3. Count the test and calibration outcomes for which the response is outside that interval.

`NestedCounterexample.finite_counterexample` proves that more than one tenth of those outcomes miss. `probability_enclosure` places the exact error strictly between 0.10383851 and 0.10383852. `interpolation_agrees` proves that the published implementation's interpolation gives the same coverage decision on every outcome of this example.

The proof counts all outcomes by a recurrence over the number of calibration rows. It uses no sampling. The [mathematical note](../nested-conformal-counterexample.pdf) explains how the example satisfies the published assumptions and derives the continuous-feature, continuous-response and fitted-regression results.

## What the sharpness check proves

`NestedSharpness.sharpness_for_actual_endpoints` takes any rational nominal error between zero and one half, and any nonnegative rational target strictly below twice that error. It proves that some finite feature grid and calibration size produce more errors than the target on fully observed test points. It counts positive-response failures from the actual upper endpoints at every test feature rank. Its rank threshold corresponds to the corrected empirical order statistic. The general theorem about all real nominal levels is proved in the note.
