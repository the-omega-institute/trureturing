using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances.KhandhawitEighthPower;

internal sealed class PairingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/KhandhawitEighthPower/Pairing.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite set of indices represents off-center points with multiplicity. The pairing relies on symmetric cosines, diagonal value one, positive radii and weighted zonal equations.",
        H("Pair identity and rigidity"),
        Blocks(
            Paragraph(Text("The source problem is Khandhawit Conjecture 4.3 at p = 4.")),
            Describe.Lean(
                DescribeId.Create("khandhawit-weightedzonalmoments-unweight"),
                DeclarationHandle.Create(Prefix + "unweight_zonal_moments"),
                H("WeightedZonalMoments unweight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal positive radii allow cancellation of the four positive radial weights."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-sum-rowkernel"),
                DeclarationHandle.Create(Prefix + "sum_rowKernel"),
                H("sum rowKernel"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weighted zonal equations reduce the sum of the row kernel to the number of indices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-rowkernel-diagonal"),
                DeclarationHandle.Create(Prefix + "rowKernel_diagonal"),
                H("rowKernel diagonal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The diagonal row value is the angular kernel at one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-pair-identity"),
                DeclarationHandle.Create(Prefix + "pair_identity"),
                H("pair identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the weighted row identities and grouping off-diagonal terms into unordered pairs gives the exact diagonal-deficit identity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-cardinality-bound"),
                DeclarationHandle.Create(Prefix + "cardinality_bound"),
                H("cardinality bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nonnegative pair sum forces the number of off-center indices to be at least d(d+3)/2."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-w4-eq-zero-iff"),
                DeclarationHandle.Create(Prefix + "W4_eq_zero_iff"),
                H("W4 eq zero iff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A pair with a valid cosine contributes zero precisely when its radii agree and its angular kernel vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-equality-rigidity"),
                DeclarationHandle.Create(Prefix + "equality_rigidity"),
                H("equality rigidity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equality forces common positive radius, angular zeros and u i j distinct from one for distinct indices i and j in the index set, and unweighted row equations."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("khandhawit-euclidean-cardinality-rigidity"),
                DeclarationHandle.Create(Prefix + "euclidean_cardinality_rigidity"),
                H("euclidean cardinality rigidity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For d at least two, a nonempty finite index set, positive radii, Euclidean unit directions and the weighted zonal equations at every unit test direction, the bound holds, and equality supplies common radius, injectivity on the index set and the unweighted equations at every unit test direction."))),
                DescribeRole.Theorem)),
        []));
}
