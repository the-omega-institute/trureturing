using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Decoherence;

internal sealed class AlternatingUnreadMeasurementConvergenceDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Decoherence/AlternatingUnreadMeasurementConvergence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp convergence, physical attainers and finite termination for alternating unread measurements.",
        H("Convergence of Alternating Unread Measurements"),
        Blocks(
            Paragraph(Text(
                "Let U carry first-basis coordinates into second-basis coordinates. "
                + "The overlap B has second-basis rows and first-basis columns. "
                + "Its entries are squared norms of entries of U. The two label sets "
                + "are disjoint vertices, and a positive entry joins its column to its row.")),
            Item("pair_hilbert_schmidt_bound", "The component residual contracts in Hilbert–Schmidt norm",
                "Subtract the component average before applying the pair powers. The real "
                + "and imaginary parts of its diagonal have zero component sums. Their "
                + "squared norms are bounded by the full squared Hilbert–Schmidt norm, "
                + "and unitary conjugation preserves the output norm."),
            Item("sharp_pair_hilbert_schmidt", "The relative Hilbert–Schmidt bound is sharp",
                "A real direction in the centered Gram eigenspace gives a diagonal input "
                + "with zero component average. It realizes the same least constant as "
                + "the coordinate half-return estimate."),
            Item("finite_pairs_iff", "A finite pair count suffices exactly at zero centered rate",
                "A positive singular value gives a positive sharp constant for every finite "
                + "positive pair count. At zero centered rate the first pair gives the limit."),
            Item("finite_pairs_iff_flat", "Flat support blocks characterize finite convergence",
                "For one pair, compare its second-basis diagonal with the transported "
                + "component average. Applying both maps to a single diagonal matrix unit "
                + "recovers the overlap entry and its required common value."),
            Item("tendsto_pair_readout", "Pair powers converge to uniform component averages",
                "The largest subunit singular value is strictly below one. The geometric "
                + "bound squeezes the squared Hilbert–Schmidt residual to zero."),
            Item("pinchings_commute_iff_flat", "The pinchings commute exactly for flat overlaps",
                "Commuting idempotents have an idempotent product preserving every "
                + "component trace. Conversely, the orthogonal component projection is "
                + "self-adjoint for trace pairing, which reverses the two pinchings."),
            Item("positive_density_attains", "A positive definite density state attains the rate",
                "A real leading subunit eigenvector has zero component sums and zero trace. "
                + "Add a sufficiently small multiple to the maximally mixed state. Every "
                + "diagonal entry remains positive, and centering recovers exactly that multiple."),
            Item("finite_density_pairs_iff_flat", "State-dependent finite convergence also forces flatness",
                "A single positive definite witness has nonzero error after every finite "
                + "positive pair count when the centered singular value is positive."),
            Item("time_zero_rate", "Time zero depends on the starting domain",
                "At time zero the error is the initial residual itself. The least constant "
                + "is one if some allowed input has a nonzero residual and zero otherwise."),
            Item("sharp_induced_hilbert_schmidt", "The induced norm has the same sharp constant",
                "The squared input norm is the sum of the squared projection and residual "
                + "norms. A centered diagonal direction has zero projection, so it also "
                + "attains the induced bound."))));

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
