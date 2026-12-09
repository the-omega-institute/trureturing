using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.FixedPoints;

internal sealed class OddCyclicFiniteChainsSharpnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The attained worst first-periodic tick for prescribed finite chain sizes and periodic alphabet size.",
        H("Sharp Transient for Odd-Sign Cyclic Finite Chains"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("synchronous-sharpness"),
                DeclarationHandle.Create("D5/S1/FixedPoints/OddCyclicFiniteChainsSharpness.synchronous_sharpness"),
                H("Sharp first-periodic tick"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let m be the smallest site size and L the maximum forward distance to a first size-m site. For every feasible periodic alphabet size r, put h equal to m minus r. The attained first periodic tick is kh plus L.")),
                    Paragraph(Text("The witness places r recurrent labels in a central interval and orders the transient labels alternately below and above that interval. A site in the first L phases has room for the innermost temporary label u_h. The ordinary edges preserve symbols, with the first size-m site mapping that extra label to the adjacent recurrent endpoint. The seam reverses the core and advances each surviving transient to the next temporary label. Extra ranks are capped on input.")),
                    Paragraph(Text("During the selected journey the symbol is u_j after j complete rounds until the first size-m site in round h. Each earlier visit to that site gives a distinct nonperiodic rank, while the r core ranks are periodic under two rounds. The acceptance theorem applied at this common alphabet size yields the exact global hitting time. The odd reorientation theorem allows any prescribed odd pattern by reflection on the same site sizes."))),
                DescribeRole.Theorem))));
}
