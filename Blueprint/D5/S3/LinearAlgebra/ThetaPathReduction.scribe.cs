using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class ThetaPathReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/ThetaPathReduction.";

    private static DocumentBlock Result(string selector, string heading, string prose) =>
        Describe.Lean(
            DescribeId.Create("theta-spn-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + selector),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shortening padded four-path copositive matrices.",
        H("Negative Schur elimination and terminal H3"),
        Blocks(
            Result("shorten_counterexample", "Removing an interior negative degree-two vertex",
                "A vertex incident to two negative path edges has positive diagonal, and its Schur complement remains COP. Its two neighbors are nonadjacent when the path has length at least three or no direct hub edge exists. Elimination creates a strictly negative shortcut, preserves the other residual off-diagonal entries and transports SPN of the complement back to the original. The native quotient graph carries the four mapped paths and has one fewer vertex. Nonpositive hub rows are preserved."),
            Result("spn_terminal_theta", "Terminal eight-vertex graph",
                "One all-negative path of length one and three paths of length three with signs negative, positive, negative have a vertex equivalence with BranchVertex. Every vertex has a negative incident edge, giving strictly positive diagonal. Inverse-square-root diagonal congruence produces branchMatrix r c d t with all parameters positive. The assumed normalized H3 theorem supplies SPN and the reverse diagonal congruence restores the original matrix."),
            Result("spn_of_nonpositive_hubs", "Shortening arbitrary padded lengths",
                "When both hub rows have no positive off-diagonal entries, each positive path has a negative edge at either end. Every excessive path length supplies an interior vertex between two negative edges. Strong induction on the entire vertex cardinality reduces to the terminal eight-vertex graph without a finite length cap.")))));
}
