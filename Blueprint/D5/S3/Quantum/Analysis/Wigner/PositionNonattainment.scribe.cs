using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class PositionNonattainmentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumStates/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Hilbert–Schmidt operator weakly commuting with position vanishes.",
        H("PositionNonattainment"),
        Blocks(
            Entry("positiontest", "positionTest", "Position Test",
                "Position multiplication on Schwartz functions.", DescribeRole.Definition),
            Entry("positiontest-apply", "positionTest_apply", "Position Test apply",
                "The value of positionTest at x is x times the original Schwartz function at x.", DescribeRole.Theorem),
            Entry("positiongraphcore", "positionGraphCore", "Position Graph Core",
                "The set of pairs consisting of a Schwartz vector in L² and its position multiplication in L².", DescribeRole.Definition),
            Entry("position-graph-mem-closure", "position_graph_mem_closure", "Position graph mem closure",
                "For every complex L² vector whose product with x lies in L², its graph pair belongs to the closure of the graph on Schwartz vectors.", DescribeRole.Theorem),
            Entry("position-commutator-extend-from-schwartz", "position_commutator_extend_from_schwartz", "Position commutator extend from schwartz",
                "A bounded weak position-commutator pairing established on Schwartz functions extends to every pair in the full first position domain by graph density.", DescribeRole.Theorem),
            Entry("position-commuting-kernel-zero", "position_commuting_kernel_zero", "Position commuting kernel zero",
                "A square-integrable position kernel whose integral operator weakly commutes with position on the full first domain vanishes almost everywhere. Resolvent multiplication determines the kernel away from a null diagonal.", DescribeRole.Theorem),
            Entry("trace-one-position-noncommuting", "trace_one_position_noncommuting", "Trace one position noncommuting",
                "Every trace-class trace-one operator has a nonzero weak position commutator on the full first domain.", DescribeRole.Theorem),
            Entry("trace-one-commutator-numerator-pos", "trace_one_commutator_numerator_pos", "Trace one commutator numerator pos",
                "If a trace-one state has Hilbert–Schmidt weak quadrature-commutator extensions, the sum of their Hilbert–Schmidt squares is strictly positive, by the position noncommutation theorem.", DescribeRole.Theorem),
            Entry("positive-trace-one-purity", "positive_trace_one_purity", "Positive trace one purity",
                "For a positive trace-one trace-class operator, its square is trace class and its trace has strictly positive real part.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
