using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingDualIndicatorSuffixOutputDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/SuffixOutput.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026metaautomatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The common kernel of the binary suffix outputs has dimension r - 1.",
        H("Binary suffix outputs on the lifted residue blocks"),
        Blocks(
            Describe.Lean(DescribeId.Create("ding-binary-suffix-output"),
                DeclarationHandle.Create(Prefix + "outputMap"), H("The full suffix-output map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Apply the bit actions in the order given by the suffix and "
                    + "read the resulting first coordinate. The map records this reading for "
                    + "every word, including the empty word."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ding-suffix-output-nullity"),
                DeclarationHandle.Create(Prefix + "finrank_ker_outputMap"), H("Nullity of the suffix-output map"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write L and R for the bit operators on the lifted state space. "
                        + "The operator L² − L leaves only the vertical C-block coordinates derived "
                        + "from the original C first coordinates. First-return observations at the "
                        + "distinct periods r − j + 1 recover those coordinates in triangular order. "
                        + "After subtracting the paired B contributions, right-step arrivals recover "
                        + "both coordinates of every A block and the remaining C coordinates.")),
                    Paragraph(Text("The common kernel consists of sums of cᵢ times "
                        + "Bᵢ(1,2) − Cᵢ₊₁(0,2), with the sum of the cᵢ equal to zero. "
                        + "Each paired vector is fixed by L, sent to zero by R, and read as one by "
                        + "the empty suffix. Its B coordinate recovers its coefficient. For r ≥ 1 "
                        + "the sum-zero condition leaves dimension r − 1, including zero at r = 1."))),
                DescribeRole.Theorem))));
}
