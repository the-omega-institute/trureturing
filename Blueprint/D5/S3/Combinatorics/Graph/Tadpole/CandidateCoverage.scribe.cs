using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Tadpole;

internal sealed class CandidateCoverageDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Tadpole/CandidateCoverage.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/alsinai2026detour");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite arithmetic candidates are detour different-distance sets and cover every such set under inclusion.",
        H("Soundness and Coverage of Tadpole Candidates"),
        Blocks(
            Paragraph(Text(
                "The tadpole T(m,n) attaches an n-edge path to one vertex of the m-cycle. A detour "
                + "different-distance set, or DDD set, is a nonempty proper vertex set for which each "
                + "outside vertex has pairwise distinct detour distances to the selected vertices. "
                + "A candidate index consists of an admissible cycle part and either the empty-tail "
                + "parameters (0,1) or a start and odd step between 1 and n. The latter parameters "
                + "give the longest bounded tail prefix that passes the mixed tests.")),
            Node("tadpole-cycle-residue-part", "cycleResiduePart", DescribeRole.Definition,
                "cycleResiduePart(m,a,q) filters all x in Fin m by x.val % q = a."),
            Node("tadpole-admissible-cycle-parts", "admissibleCycleParts", DescribeRole.Definition,
                "admissibleCycleParts(m) is the union of all singleton labels, the pairs of opposite "
                + "val parity when m is even, and cycleResiduePart(m,a,q) for values a,q of labels "
                + "in Fin m where 1 ≤ a < q, q > 1 is an odd divisor of m, and Nat.div(m,q) ≥ 3."),
            Node("tadpole-candidate-tail-parameters", "candidateTailParameters", DescribeRole.Definition,
                "candidateTailParameters(n) contains (0,1) and all pairs (a,s) with 1 ≤ a,s ≤ n "
                + "and s % 2 = 1."),
            Node("tadpole-candidate-index", "CandidateIndex", DescribeRole.Definition,
                "CandidateIndex(m) has fields cycle of type Finset (Fin m), and start and step "
                + "of type ℕ. Equality is decidable."),
            Node("tadpole-candidate-indices", "candidateIndices", DescribeRole.Definition,
                "candidateIndices(m,n) takes the product of admissibleCycleParts(m) and "
                + "candidateTailParameters(n), then maps (C,(a,s)) to the CandidateIndex with "
                + "cycle C, start a and step s."),
            Node("tadpole-candidate-length", "candidateLength", DescribeRole.Definition,
                "candidateLength(n,i) is zero if i.start = 0. Otherwise it is "
                + "longestPrefix(i.cycle,cycleDistance,cycleDepth,n,i.start,i.step)."),
            Node("tadpole-candidate-realization", "candidate", DescribeRole.Definition,
                "candidate(n,i) = prefixCandidate(n,i.cycle,i.start,i.step,candidateLength(n,i))."),
            Node("tadpole-candidate-valid-prefix", "candidate_prefix_valid", DescribeRole.Theorem,
                "For i in candidateIndices(m,n), i.step is positive and every k < candidateLength(n,i) "
                + "satisfies 1 ≤ height(i.start,i.step,k) ≤ n."),
            Node("tadpole-candidate-cardinality", "candidate_card", DescribeRole.Theorem,
                "For i in candidateIndices(m,n), card(candidate(n,i)) = card(i.cycle) + candidateLength(n,i)."),
            Node("tadpole-candidate-indices-nonempty", "candidateIndices_nonempty", DescribeRole.Theorem,
                "For m ≥ 3 and n ≥ 1, candidateIndices(m,n) is nonempty."),
            Node("tadpole-maximal-candidate-attached-path", "exists_maximal_candidate_card_tail_add_one",
                DescribeRole.Theorem,
                "For m ≥ 3 and n ≥ 1, some i in candidateIndices(m,n) satisfies "
                + "Maximal IsDDD (candidate(n,i)) and card(candidate(n,i)) = n + 1."),
            Describe.Lean(
                DescribeId.Create("tadpole-indexed-candidate-is-ddd"),
                DeclarationHandle.Create(Owner + "candidate_isDDD"),
                H("Every indexed candidate is a DDD set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For m ≥ 3 and any natural tail length n, every i in candidateIndices(m,n) "
                        + "satisfies IsDDD(candidate(n,i)). The admissible cycle part is nonempty and proper. "
                        + "It contains the cycle observers that tie two selected cycle vertices, and its "
                        + "selected vertices have distinct detour distances from the attachment. The "
                        + "odd-step tail prefix contains the tail observers that tie two selected tail "
                        + "vertices. The mixed tests ensure that any observer tying a selected cycle "
                        + "vertex and a selected tail vertex is also selected."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tadpole-ddd-set-candidate-superset"),
                DeclarationHandle.Create(Owner + "exists_candidate_superset"),
                H("Every DDD set is contained in an indexed candidate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For m ≥ 3 and n ≥ 1, every finset S in Vertex(m,n) with IsDDD(S) is contained "
                        + "in candidate(n,i) for some i in candidateIndices(m,n). If S lies entirely on the tail, "
                        + "use the full attached path including the cycle attachment vertex. Otherwise "
                        + "the cycle part of S is admissible and is kept. Use the empty-tail index if S "
                        + "has no tail vertices. A nonempty selected tail is a bounded odd-step prefix, "
                        + "with step 1 available for a singleton. Its mixed observer conditions show "
                        + "that each term passes the tests, so the longest passing prefix with the same "
                        + "start and step contains it."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, DescribeRole role, string description) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(declaration),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(description))), role);
}
