using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class AlternatingUnreadMeasurementSpectralCasesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementSpectralCases.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unit-mode counts, overlap rank and special cases of the alternating measurement return.",
        H("Spectral Cases of Alternating Unread Measurements"),
        Blocks(
            Paragraph(Text(
                "Let U carry first-basis coordinates into second-basis coordinates. "
                + "The overlap B has second-basis rows and first-basis columns. "
                + "Its entries are squared norms of entries of U. The two label sets "
                + "are disjoint vertices, and a positive entry joins its column to its row.")),
            Item("unit_singular_multiplicity", "Each component contributes one unit singular value",
                "The first-basis averaging matrix fixes the unit eigenvectors of the "
                + "Gram matrix and kills all the others. Its trace counts the unit modes. "
                + "The trace also counts the components because each component contributes one."),
            Item("rank_iff_flat", "The minimal overlap rank is the component count",
                "The Gram matrix has the same rank as the overlap. Equality with the "
                + "component count means its only nonzero eigenvalues are unit ones."),
            Item("sharp_first_basis_return", "The physical first-basis return has the sharp return rate",
                "Apply the full Gram power to each part of the centered input diagonal. "
                + "After n positive returns the unsquared error constant is the largest "
                + "subunit singular value raised to 2n."),
            Item("return_reindex", "Return matrices transform under independent basis relabelings",
                "In the Gram product the row permutation cancels by reindexing the sum. "
                + "The column permutation acts on both indices of the resulting return matrix."),
            Item("uniform_overlap_one_pair", "A fully uniform overlap gives global uniformity",
                "Every positive row and column belongs to the same component. "
                + "For example, all entries of a normalized Fourier basis have "
                + "squared magnitude equal to the reciprocal of the dimension."),
            Item("plane_rotation_rate", "The centered rotation rate is the absolute double-angle cosine",
                "When both sine and cosine are nonzero the overlap is connected. "
                + "The Gram trace and the single unit eigenvalue leave cosine squared "
                + "of twice the angle as its remaining eigenvalue."),
            Item("no_uniform_two_label_rate", "Two labels already allow arbitrarily slow rates",
                "Positive rotation angles tending to zero keep every overlap entry "
                + "positive and make the centered singular value approach one."),
            Item("singleton_hadamard_one_pair", "A singleton and a Hadamard block retain two masses",
                "The overlap has two flat components and hence two unit singular values. "
                + "One pair retains the singleton diagonal entry and assigns half the "
                + "total mass of the Hadamard component to each of its two entries."))));

    private static DocumentBlock Item(string name, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Owner + name),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))),
            DescribeRole.Theorem);
}
