using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class ConeAddressCharacterGramDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/ConeAddressCharacterGram.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two rational Gram blocks for the antipodally matched tetrahedral addresses.",
        H("The character Gram and its physical adjoints"),
        Blocks(
            Entry("orthogonal-character-basis", "The rational character basis", "character_basis_orthogonal",
                "Use the same four sign characters on both antipodally matched copies of the "
                + "tetrahedron. Their half-weighted sign columns form an orthogonal rational basis."),
            Entry("matched-character-pairing", "Pairings of all four characters", "phase_fixed_character_pairing",
                "Use the twelve-copy rational code Gram with entries 1, 64/729, 1/729, and 0 "
                + "at Hamming distances zero through three. Distinct characters pair to zero. "
                + "A matching character has the corresponding two-by-two Gram block divided by 729."),
            Entry("two-gram-blocks", "Trivial and nontrivial blocks", "twelve_copy_blocks",
                "The trivial block has diagonal 732 and off-diagonal 192. Each nontrivial block "
                + "has diagonal 728 and off-diagonal minus 64, with the same overall factor 1/729."),
            Entry("physical-gram-adjoint", "Adjoints on the character blocks", "phase_fixed_adjoint",
                "If H is the unscaled two-by-two block, the pairing determines the adjoint as "
                + "the inverse of H times the transpose of the operator times H. The factor 1/729 "
                + "cancels. This is the Gram-adjoint part of "
                + "https://github.com/the-omega-institute/trureturing-requests/issues/1536."))));

    private static DocumentBlock Entry(string id, string title, string name, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
