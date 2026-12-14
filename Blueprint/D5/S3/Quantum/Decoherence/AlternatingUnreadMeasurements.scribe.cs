using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class AlternatingUnreadMeasurementsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurements.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive overlap components govern alternating rank-one unread measurements.",
        H("Alternating Rank-One Unread Measurements"),
        Blocks(
            Paragraph(Text(
                "Let U carry first-basis coordinates into second-basis coordinates. "
                + "The overlap B has second-basis rows and first-basis columns. "
                + "Its entries are squared norms of entries of U. The two label sets "
                + "are disjoint vertices, and a positive entry joins its column to its row.")),
            Item("overlap_energy", "The squared norm deficit is a sum of row variances",
                "In each row expand the weighted squared deviations from the row mean. "
                + "The row sums give the mean term and the column sums recover the original "
                + "squared norm. The deficit vanishes exactly when the value on each positive "
                + "edge agrees with its row mean."),
            Item("pair_readout_power", "Pair powers in second-basis coordinates",
                "The first pinching extracts the diagonal. The second pinching multiplies "
                + "those weights by B and transports the resulting diagonal operator back "
                + "to the first basis. Each intervening return multiplies by the transpose of B."),
            Item("first_basis_return", "Return powers in first-basis coordinates",
                "Reading the first-basis diagonal after a whole pair supplies the final transpose. "
                + "Independent changes of labels act by the corresponding row and column "
                + "permutations. The return uses the Gram matrix in first-basis coordinates."),
            Item("pair_fixed_iff", "Fixed operators have one coefficient per component",
                "A fixed operator has a diagonal fixed by the Gram matrix. Apply the row "
                + "variance identity to the real and imaginary parts and propagate equality "
                + "along paths. Conversely, the two diagonals intertwine with U when they "
                + "share a coefficient on each positive edge."),
            Item("component_balance", "Every component is balanced",
                "Sum the entries in a component first by rows and then by columns. "
                + "Every row and column within the component has its full mass there."),
            Item("component_readout_unique", "Uniform component averages preserve the component masses",
                "Each diagonal coefficient is the corresponding component trace divided "
                + "by the number of its first-basis labels. This is the unique fixed operator "
                + "with those component traces."),
            Item("return_spectral_energy", "Spectral weights for the two endpoints",
                "The positive semidefinite Gram matrix has a real orthonormal eigenbasis. "
                + "The squared norms are quadratic forms in powers of that matrix. "
                + "A second-basis endpoint after n plus one pairs gives exponent 2n plus one "
                + "on its eigenvalues. A first-basis endpoint after n returns gives exponent 2n."),
            Item("sharp_coordinate_rates", "Sharp rates after removing every unit mode",
                "Remove the unit eigenspace of the Gram matrix. The largest remaining "
                + "singular value is zero if there are no remaining modes. For a positive "
                + "remaining singular value, a real eigenvector attains the coordinate estimate. "
                + "Kayalar and Weinert, Error bounds for the method of alternating projections, "
                + "doi:10.1007/BF02551235, give the general two-projection norm formula."),
            Item("component_projector_coordinates", "Component projectors are common to both bases",
                "The indicator diagonal in the first basis transports under conjugation by U "
                + "to the indicator diagonal in the second basis. Its trace pairing with "
                + "an operator gives the total input weight in the component."),
            Item("component_mass_invariant", "Every pair preserves component traces",
                "Move the common projector across the unitary using trace cyclicity. "
                + "In each basis its diagonal form makes its trace pairing insensitive to "
                + "discarded off-diagonal entries."),
            Item("component_readout_orthogonal", "The residual is Hilbert–Schmidt orthogonal to the fixed space",
                "Each fixed matrix is diagonal and constant on each component. Its trace "
                + "pairing with the centered input is a sum of component masses of the "
                + "residual, which vanish by construction."))));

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
