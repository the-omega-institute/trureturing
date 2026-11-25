using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.HypercubeCritical.CoordinateHalves;

internal sealed class Q9PairedGeometricObstructionDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Combinatorics/Graph/HypercubeCritical/CoordinateHalves/Q9PairedGeometricObstruction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The paired syndrome forces signed squared energy at least 48.",
        H("The paired syndrome forces signed squared energy at least 48"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("paired-energy-ge-48-native"),
                DeclarationHandle.Create(Module + ".paired_energy_ge_48_native"),
                H("The paired syndrome forces signed squared energy at least 48"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The odd coefficients form the paired syndrome and the signed adjacency rows are divisible by four.")),
                    Paragraph(Text("Put unit signs on the sixteen syndrome sites. The two-neighbor structure and Huang's squared operator identity give exactly 32 nonzero rows. Each requires a correction. An exterior correction reaches at most four rows and costs at least four units of energy. An interior correction reaches at most eight rows and costs at least eight. Counting the rows gives the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("no-paired-fold-at-order-72"),
                DeclarationHandle.Create(Module + ".no_paired_fold_at_order_72"),
                H("The paired syndrome excludes the order-72 signed fold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For twelve even dimers and forty-eight singletons, the signed fold and disjoint supports force sixteen units of even singleton energy. The paired syndrome forces at least twenty-four.")),
                    Paragraph(Text("For Hong–Wu–Xia, Section 7, Problem 2, this excludes the paired-syndrome branch for every count of the odd singleton contacts. https://arxiv.org/html/2610.09483v1#Thmproblem2"))),
                DescribeRole.Theorem)),
        []));
}
