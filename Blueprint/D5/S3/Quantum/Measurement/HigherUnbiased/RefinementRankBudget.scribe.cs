using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class RefinementRankBudgetDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/RefinementRankBudget.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Global finite-incidence endgame for arbitrary continuous complex refinement of binary elliptic-spread quaternionic Pauli MUBs.",
        H("Directed rank-one budget and nonsingular-incidence saturation"),
        Blocks(
            Paragraph(Text("The written quantum proof derives actual common Bloch row-space orthogonality, the rank-one neighbor character constraint and the exact three-member nonsingular perpendicular count from the Pauli geometry, for every binary elliptic spread at quaternionic dimension at least four. The native module formalizes the complete global finite combinatorial endgame on the directed rank-one relation, the literal missing-axis label sets and aligned-contact injections: all nonaligned members are eliminated, including exceptional dimension four. The operator and character-to-incidence bridges remain written and exactly replayed, not asserted kernel-verified here.")),
            Describe.Lean(DescribeId.Create("mem-edges"), DeclarationHandle.Create(Module + "mem_edges"),
                H("Directed rank-one edge membership"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each edge is exactly one distinct source and target in the chosen finite member set."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edges-card"), DeclarationHandle.Create(Module + "edges_card"),
                H("Directed edge-cardinality decomposition"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count the genuinely disjoint outgoing fibers."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-edges-card"), DeclarationHandle.Create(Module + "all_edges_card"),
                H("Complete ordered off-diagonal carrier"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each source has card(S) minus one possible targets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-cover-lower"), DeclarationHandle.Create(Module + "edge_cover_lower"),
                H("Rank-one cover of all unordered pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The directed edges and their reversals cover the complete ordered off-diagonal carrier."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nonpauli-budget"), DeclarationHandle.Create(Module + "nonPauli_budget"),
                H("At most five non-Pauli-aligned members"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At least one rank-one side on every pair and at most two outgoing neighbors force this bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("five-member-saturation"), DeclarationHandle.Create(Module + "rank_five_saturation"),
                H("Exact saturation on five members"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At equality every member has exactly two outgoing rank-one neighbors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dimension-budget"), DeclarationHandle.Create(Module + "dimension_budget"),
                H("Only the exceptional four-dimensional case can survive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The aligned-contact injection and size budget force d=4, five nonaligned members, four aligned members."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-nonpauli"), DeclarationHandle.Create(Module + "no_nonPauli"),
                H("Global finite-incidence exclusion including d=4"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The contact injection saturates the missing-axis label set, and two rank-one neighbors then supply four distinct members incident to one nonsingular label, contrary to the triple bound."))), DescribeRole.Theorem)
        )));
}
