using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithSums;

internal sealed class RoundedSumFiberDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ArithSums/RoundedSumFiber.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The half-away rounded integer sum map has sharp fiber-size and coordinate-diameter bounds in even dimension, and a sharp single-coordinate bound in every positive dimension.",
        H("Sharp size and coordinate diameter of rounded integer sum fibers"),
        Blocks(
            Describe.Lean(DescribeId.Create("rounded-sum-sharp-fiber"),
                DeclarationHandle.Create(Owner + "sharp_fiber"),
                H("Sharp fiber size with half-away-from-zero rounding"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For an integer tuple of even length m at least two, add its total sum to each entry, divide each result by twice m, and round to the nearest integer. At an exact half the rounding is away from zero.")),
                    Paragraph(Text("An accumulated tuple comes from a unique integer input precisely when its sum is divisible by m + 1. Each nonzero output label restricts its accumulated entry to a consecutive interval of 2m integers. The lower endpoint is included for positive labels and the upper endpoint for negative labels. A zero label permits 2m − 1 integers and can be enclosed in a length-2m interval. Shifting each interval by its starting point reduces an upper bound on the fiber to counting residue words with a fixed sum.")),
                    Paragraph(Text("Modulo m + 1, the interval of letter indices comprises two full residue cycles with the final two letters removed. The deviation from uniformity in the m-fold sum count is governed by the counts of binary words on those two missing residues. Since m is even, the largest deviation occurs at the middle binomial coefficient.")),
                    Paragraph(Text("Every fiber is finite. Its maximum size is ((2m)^m − 2^m)/(m + 1) plus the binomial coefficient of m choose m/2. Writing m = 2d, the constant label d(d + 1) is positive, uses full intervals, and puts their residue constraint at a maximizing sum. It therefore attains the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rounded-sum-sharp-coordinate"),
                DeclarationHandle.Create(Owner + "sharp_coordinate"),
                H("Sharp diameter at a prescribed coordinate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In even dimension m at least two, fix any input coordinate. Among pairs of inputs with the same rounded output, the largest absolute difference at that coordinate is the floor of (2m − 1) squared divided by m + 1. The bound can be attained with all output labels positive.")),
                    Paragraph(Text("Each accumulated coordinate difference has magnitude at most 2m − 1. The prescribed input difference is the corresponding accumulated difference minus the total accumulated difference divided by m + 1. The bound comes from taking opposite extremes at the chosen coordinate and elsewhere. A correction at one other coordinate makes the total difference divisible by m + 1 and loses exactly the remainder in the upper bound. Shifting a positive output label places both accumulated tuples on the allowed residue class."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rounded-sum-sharp-single-coordinate"),
                DeclarationHandle.Create(Owner + "sharp_single_coordinate"),
                H("Sharp diameter with every other coordinate fixed"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In every positive dimension m, two inputs with a common rounded output that agree away from a prescribed coordinate can differ there by at most m − 1. The accumulated difference at that coordinate is twice the input difference. Starting from the all-ones input and increasing just that coordinate by m − 1 realizes equality, with the constant output one."))),
                DescribeRole.Theorem)),
        []));
}
