using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FiniteGroupHeapDiscrepancyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many heap comparisons must fail when the involution counts differ?",
        H("A quarter lower bound for finite group heap discrepancy"),
        Blocks(
            Describe.Lean(DescribeId.Create("unequal-involutions"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/FiniteGroupHeapDiscrepancy.heap_discrepancy_quarter"),
                H("Unequal involution counts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let p be a bijection between finite groups G and H with "
                    + "different numbers of nonidentity involutions. At least one quarter of the "
                    + "ordered triples (x,y,z) fail the equality p(xy⁻¹z) = p(x)p(y)⁻¹p(z). "
                    + "Reversing the bijection preserves the number of failures. A surplus in G "
                    + "forces a left-difference row with no strict majority. Two double counts "
                    + "compare its disagreements with the failed triples.")),
                    Paragraph(Text("The identity bijection has zero failures, so the count "
                    + "hypothesis cannot simply be removed. The covers in Omega Mathematics §1.3 "
                    + "have 13 and 1 nonidentity involutions. An exhibited relabeling fails on "
                    + "27,648 of 48³ triples and attains the bound."))),
                DescribeRole.Theorem)),
        []));
}
