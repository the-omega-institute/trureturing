using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviLowResidues;

internal sealed class JohnsonRaviLowResiduesCappedFiberProfileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviLowResidues/CappedFiberProfile";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact directional losses and a rank-four occupancy bound from a local slice condition.",
        H("Directional losses and profile charges for rank-four edit fibers"),
        Blocks(Describe.Lean(
            DescribeId.Create("johnson-ravi-capped-edit-fiber-profile"),
            DeclarationHandle.Create(Module + ".capped_edit_fiber_profile"),
            H("Profile cost of majority edits"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Take four independent shifts and round B by majority in cosets of their span. In each coset the two sign sizes are zero and the original minority occupancy, in the order determined by the majority. There are at most 40 edits per coset.")),
                Paragraph(Text("Each basis shift fixes the rounded set. Its ambient loss is exactly the sum of the local losses for both edit signs over all cosets. In each coset it is the original fiber's directional loss that splits over the two local signs. With the local slice condition the sum of their two profile charges is bounded by that original fiber's total basis loss.")),
                Paragraph(Text("Transport an edit fiber to the coordinate grid and place an axis of largest loss ℓ last. Write D for total basis loss, and a,b,c for the three slice sizes. Their spread is at most ℓ. The other axes cost at least Q=p₃(a)+p₃(b)+p₃(c), so D≥Q+ℓ and D≤4ℓ imply 3D≥4Q. The stronger of the old profile p₄(a+b+c), Q+spread, and ceil(4Q/3) is a lower bound for D. The certificate checks this bound on the 1,771 sorted triples of sum at most 40, each size at most 27 and spread at most 21. The resulting profile improves the old one at occupancies 22 through 35. Elsewhere on the minority range the two profiles agree. A spread at most 21 on one largest-loss axis suffices at the improved sizes. An ambient cap of 21 on each basis direction implies the local condition in all fibers and bounds the total charge by the ambient basis loss."))),
            DescribeRole.Theorem))));
}
