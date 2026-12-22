# Eight-vertex graph check

This program verifies a finite graph claim used in an earlier eight-color argument. Its output does not decide the existence of an eight-color counterexample in $B_{32}$. The accompanying [status record](RESEARCH_STATUS.json) identifies the scope of the undecided search.

```sh
c++ -std=c++20 -O2 verify_eight_graphs.cpp -o /tmp/rkd5-verify-eight
/tmp/rkd5-verify-eight
```

Compare the output with [the archived result](EIGHT_GRAPH_CHECK.txt).
