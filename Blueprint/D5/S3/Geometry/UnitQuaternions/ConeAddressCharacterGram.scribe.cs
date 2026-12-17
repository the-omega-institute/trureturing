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
                "Label the even-sign tetrahedron by (u,v,u+v) in binary sign coordinates. Add the "
                + "side label to all three signs for its antipode. The four half-weighted sign "
                + "characters on each side form an orthogonal rational basis."),
            Entry("matched-character-pairing", "Pairings of all four characters", "phase_fixed_character_pairing",
                "Use the twelve-copy rational code Gram with entries 1, 64/729, 1/729, and 0 "
                + "at Hamming distances zero through three. Distinct characters pair to zero. "
                + "A matching character has the corresponding two-by-two Gram block divided by 729."),
            Entry("two-gram-blocks", "Trivial and nontrivial blocks", "twelve_copy_blocks",
                "The trivial block has diagonal 732 and off-diagonal 192. Each nontrivial block "
                + "has diagonal 728 and off-diagonal minus 64, with the same overall factor 1/729."),
            Entry("cone-translation-character-blocks", "Character blocks of the cone commutant",
                "commutant_fourier_blocks_iff",
                "Each translation of the two corner bits acts by its character signs. The four "
                + "characters are distinct, so commuting with every translation is equivalent to "
                + "having no entries between different characters."),
            Entry("normal-commutant-product", "The extending algebra is a product of four matrix algebras",
                "normal_commutant_alg_equiv",
                "Fourier conjugation preserves products. A commuting matrix is block diagonal in the four "
                + "characters. Extracting the four two-by-two blocks preserves addition, multiplication "
                + "and scalars, and inverse Fourier conjugation reconstructs every four-block tuple."),
            Entry("physical-gram-adjoint", "The physical adjoint on the cone commutant",
                "commutant_adjoint_iff",
                "The physical Gram becomes the four blocks above, with common factor 1/729. "
                + "The determinants of the two unscaled block types are 498960 and 525888. For "
                + "commutant operators the adjoint equation holds exactly when each corresponding "
                + "block is the inverse Gram times the transposed operator block times the Gram. "
                + "This gives the adjoint criterion in "
                + "https://github.com/the-omega-institute/trureturing-requests/issues/1536."))));

    private static DocumentBlock Entry(string id, string title, string name, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);
}
