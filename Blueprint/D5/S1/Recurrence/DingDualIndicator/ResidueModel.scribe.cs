using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingDualIndicatorResidueModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/ResidueModel.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026metaautomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reachable rational residue blocks have dimension r^2 + 4r + 2.",
        H("Reachable residue blocks for the dual indicator recurrence"),
        Blocks(
            Node("b", "The natural-valued sequence", DescribeRole.Definition,
                "Start at b(0) = 0 and b(1) = 1. An even index reads the half-index. The odd "
                + "term at 2n+1 is 2b(n) when 2^r does not divide b(n), and b(n) + b(n+1) otherwise. "
                + "The integer recurrence is proved for this construction in the rank module."),
            Node("StateSpace", "The lifted pair space", DescribeRole.Definition,
                "A state is a finite sum of rational consecutive-pair coordinates, with one "
                + "summand per residue block modulo 2^r. Put pⱼ = 2^j mod 2^r, so pᵣ = 0. "
                + "The Cⱼ blocks have residues (0,pⱼ) for 0 ≤ j ≤ r. The Aᵢⱼ blocks have "
                + "residues (pᵢ,pⱼ) for 0 ≤ j ≤ i < r. The Bᵢ blocks have residues (pᵢ,pᵢ₊₁) "
                + "for 0 ≤ i < r and satisfy the exact relation y = 2x. The other summands "
                + "are full planes. The two bit actions respect the block transitions and "
                + "the readout is the sum of first coordinates."),
            Node("span_liftedState", "Actual consecutive pairs span the direct sum", DescribeRole.Theorem,
                "For r ≥ 1 the initial pair (0,1) and closure under the two bit actions place "
                + "each actual pair in a unique block. Explicit binary indices give two "
                + "linearly independent pairs in each plane block and a nonzero pair on each "
                + "B line. The plane construction includes Cᵣ, the block with both residues zero. "
                + "The lifted actual pairs therefore span the whole state space."),
            Node("finrank_stateSpace", "Dimension of the lifted pair space", DescribeRole.Theorem,
                "The summands consist of r(r+1)/2 A planes, r+1 C planes and r B lines, giving "
                + "r² + 4r + 2 rational dimensions. The suffix-output kernel accounts for the "
                + "difference between this dimension and the full 2-kernel rank."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, string prose) =>
        Describe.Lean(DescribeId.Create("ding-residue-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);
}
