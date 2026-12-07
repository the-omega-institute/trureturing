using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HopfTransport;

internal sealed class WernerPauliCouplingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/AURICOmega/HopfTransport/WernerPauliCoupling.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-cell singlet can have a range of isotropic outputs with fixed one-cell Pauli noise.",
        H("The Werner interval at fixed Pauli marginals"),
        Blocks(
            Describe.Lean(DescribeId.Create("marginals"), DeclarationHandle.Create(Prefix + "HasPauliMarginals"),
                H("Joint law with fixed marginals"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the label order I, X, Y, Z, a joint law is a nonnegative real table with both "
                    + "row and column sums equal to (p₀, a, a, b). These marginals fix the single-cell noise."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("singlet-tensor"), DeclarationHandle.Create(Prefix + "singletTensor"),
                H("Singlet correlation after paired Pauli conjugation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The singlet starts with correlation tensor −I. Each label acts by a diagonal "
                    + "sign matrix with entries 1 and −1. Weight each pair of signs by its joint "
                    + "probability. The resulting tensor is diagonal and its entries are the negatives "
                    + "of the averaged sign products."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exact-interval"), DeclarationHandle.Create(Prefix + "exists_hopfWernerTensor_iff"),
                H("Sharp interval for the isotropic output"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Take real c, d and t with c ≤ d, −c ≤ d and 2d ≤ 1+c. On each side fix the "
                    + "label marginals to ((1+c+2d)/4, (1−c)/4, (1−c)/4, (1+c−2d)/4). For any real "
                    + "three-dimensional matrix R with transpose times R equal to I, there exists "
                    + "a joint law whose singlet correlation tensor after conjugation by R equals −tI "
                    + "exactly when max(−1/3, 2d−1) ≤ t ≤ 1. The three nonzero Pauli label differences "
                    + "then each have probability r=(1−t)/4. Normalization gives r ≤ 1/3 and cutting "
                    + "the labels into {I,X} and {Y,Z} gives r ≤ (1−d)/2. A symmetric joint table "
                    + "attains each value between zero and the smaller upper bound."))),
                DescribeRole.Theorem)),
        []));
}
