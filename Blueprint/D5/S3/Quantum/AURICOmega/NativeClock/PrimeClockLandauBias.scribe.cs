using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class PrimeClockLandauBiasDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/omegainstitute2026primeclocklandau");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Landau bias of the two prime clocks",
        H("Landau bias of the two prime clocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("octant-shutter-reflection"),
                DeclarationHandle.Create(Owner + ".octantShutter_reflect"),
                H("Reflection of the smoothed octant shutter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Reversing the ordinate multiplies the shutter by the parity sign of its Walsh mask at every finite smoothing order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("joint-ordered-correction"),
                DeclarationHandle.Create(Owner + ".joint_ordered_correction"),
                H("The ordered correction for distinct prime clocks"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The frozen riemannHypothesis declaration supplies the critical-line step in the fixed-base phase limit. Take the height limit with multiplicity at each fixed smoothing order. The mixed modes vanish in that height limit. Taking the smoothing limit next evaluates each marginal through its Poisson mean."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-clock-classification"),
                DeclarationHandle.Create(Owner + ".twoClock_classification"),
                H("Six ordinary visible biases at bases two and three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Among the 63 nonconstant mask pairs, the three even Walsh masks on each margin give the six nonzero ordered corrections. The analytic Poisson integrals determine their signs. All six are negative. Each mode has a fixed normalized one-call Choi entry equal to its Walsh moment divided by sixteen for every real signed gate weight."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("base-three-mask-three"),
                DeclarationHandle.Create(Owner + ".base_three_mask_three"),
                H("The exact coefficient at base three and mask three"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The height-normalized ordered coefficient at base three and mask three equals the negative logarithm of three divided by three times pi."))),
                DescribeRole.Theorem))));
}
