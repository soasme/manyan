---- MODULE svg_layout_no_view ----
\* NodesOfDirectedMultiGraph fails for options without the view's size, as
\* TLC (#1350).
EXTENDS Naturals, TLC, SVG
ASSUME PrintT(NodesOfDirectedMultiGraph({}, {}, <<>>))
====
