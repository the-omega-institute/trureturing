using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubdirectProducts;

internal sealed class DoubleDerivedPairDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Double derived subgroups of pair projections", H("Double derived subgroups of pair projections"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("subdirect-double-derived-pair"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubdirectProducts/DoubleDerivedPair.double_derived_eq_prod"),
                H("The double derived subgroup is the supported product"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let K be a subgroup of A times A with both coordinate " +
                    "maps onto, and let B be a subgroup of A. Assume the ambient double " +
                    "derived subgroup A'' equals B and [B,A'] equals B. Then K'' equals " +
                    "B times B if and only if B times B is contained in K. All commutators here are subgroup " +
                    "commutators in the displayed ambient group. Finiteness is unnecessary, " +
                    "and normality of B follows from its equality with A''.")),
                    Paragraph(Text("Assume B times B is contained in K. For a supported element (b,1), " +
                    "commute with a lift in K " +
                    "of any element of A under the first coordinate map. The resulting " +
                    "supported commutators generate B times 1 inside K', because [B,A'] " +
                    "equals B and A' is contained in A. Mathlib's map_commutator identifies " +
                    "the first-coordinate image of K' with A'. Repeat the supported " +
                    "commutation with K' to put B times 1 inside K''. Interchanging the " +
                    "coordinates gives 1 times B inside K''. Applying " +
                    "map_commutator twice shows that both coordinate images of K'' " +
                    "equal A''=B, giving the upper inclusion. For the converse implication, " +
                    "K'' is contained in K' and hence in K, so K''=B times B forces " +
                    "B times B to be contained in K.")),
                    Paragraph(Text("For a subgroup P of A cubed, apply the theorem to each " +
                    "pair image K. Subgroup.map_commutator, used twice with the pair " +
                    "homomorphism, identifies the image of P'' with K''. Thus the exact " +
                    "pair-image hypotheses in this statement supply pair surjectivity onto " +
                    "B times B after restricting to B cubed. Establishing those hypotheses " +
                    "for a concrete group remains a separate application."))), DescribeRole.Theorem))));
}
