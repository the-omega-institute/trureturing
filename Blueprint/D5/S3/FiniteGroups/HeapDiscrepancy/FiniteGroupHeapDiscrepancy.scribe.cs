using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class FiniteGroupHeapDiscrepancyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many heap comparisons must fail when the involution counts differ?",
        H("Involution counts and finite group heap discrepancy"),
        Blocks(
            Describe.Lean(DescribeId.Create("unequal-involutions"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/HeapDiscrepancy/FiniteGroupHeapDiscrepancy.heap_discrepancy_quarter"),
                H("Unequal involution counts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let G be finite and let p be a bijection from G to H, so H is finite. For "
                    + "groups with different numbers of nonidentity involutions, at least one quarter of the "
                    + "ordered triples (x,y,z) fail the equality p(xy⁻¹z) = p(x)p(y)⁻¹p(z). "
                    + "Reversing the bijection preserves the number of failures. A surplus in G "
                    + "forces a left-difference row with no strict majority. Two double counts "
                    + "compare its disagreements with the failed triples.")),
                    Paragraph(Text("The identity bijection has zero failures, so the count "
                    + "hypothesis is essential. A constant map from the Klein four group to the cyclic group of order four preserves every heap triple despite their unequal involution counts, so the bijection premise also matters. The covers in Omega Mathematics §1.3 "
                    + "have 13 and 1 nonidentity involutions. A direct finite count finds 27,648 failures "
                    + "among the 48³ ordered triples for the exhibited relabeling, attaining the bound. "
                    + "The written classification of equality uses a separate argument.")),
                    Paragraph(Text("[Bilingual chapter](https://github.com/the-omega-institute/trureturing-books/commit/198e79549281efd3b1a6720e911e3f029e4c5c4f) · "
                    + "[Finite sharpness computation](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7249390791) · "
                    + "[Equality classification](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7249590871)"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("involution-gap"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/HeapDiscrepancy/FiniteGroupHeapDiscrepancy.heap_discrepancy_involution_gap"),
                H("The size of the involution surplus"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let n be the common order of the groups, let Δ be the absolute difference of their nonidentity involution counts, "
                    + "and let D be the number of failed ordered triples for a bijection between them. Then n²Δ ≤ 2D. "
                    + "Orient the bijection from the group with more involutions. The source involutions with a strict-majority target difference "
                    + "inject into the target involutions. At least Δ source rows therefore have every fiber of size at most n/2. "
                    + "In each such row at least n²/2 ordered pairs have different values. These pairs correspond to disjoint sets of failed triples.")),
                    Paragraph(Text("For the elementary abelian group of order eight and the cyclic group of order eight, the involution counts are seven and one. "
                    + "The two estimates give 128 and 192 failed triples, respectively. A separate exhaustive computation on all 40,320 bijections finds the minimum 224.")),
                    Paragraph(Text("[Order-eight calculation and reproduction](https://github.com/the-omega-institute/trureturing/issues/35659#issuecomment-7251111498)"))),
                DescribeRole.Theorem)),
        []));
}
