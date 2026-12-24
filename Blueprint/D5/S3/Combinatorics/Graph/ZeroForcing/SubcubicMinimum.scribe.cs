using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ZeroForcing;

internal sealed class SubcubicMinimumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Thirty-five is the least order of an ordinary zero-forcing log-concavity failure when the complement has maximum degree at most three.",
        H("The minimum order for a subcubic complement"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("order35-minimum"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/ZeroForcing/SubcubicMinimum.order35_minimum"),
                H("The least order is thirty-five"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/SetFamilies/kishore2026zeroforcing")),
                Blocks(
                    Paragraph(Text(
                        "Let H be any finite simple subcubic graph of order n, and put G = Hᶜ. The coefficient c_j of degree n−j in the ordinary zero-forcing polynomial of G counts the j-element initially white sets whose blue complement forces all vertices of G. A strict failure is c_j² < c_(j−1) × c_(j+1) at an index 1 ≤ j < n, as in Kishore, §3. There exists such an H of order 35 with a strict failure at j = 3. For every n < 35 and every such H of order n, all indices 1 ≤ j < n satisfy c_j² ≥ c_(j−1) × c_(j+1).")),
                    Paragraph(Text(
                        "A strict failure below order 35 requires n ≥ 5 and j = 3. It gives a connected component of H that fails the stronger score test, so its rank-three contribution squared is less than n choose 2 times its rank-four contribution. Such a component has order at most ten. For a representative of order m, the checker recomputes the successful internal triple and quadruple counts and the counts of successful internal pairs and triples with a common H-neighbor. At ambient order n each of these successful residues supplies n−m outside extensions. The checker verifies 65,602 rank-three score inequalities in total across 2,571 representatives, one per representative at each ambient order max(5,m) ≤ n ≤ 34. The component isomorphism transports the verified inequality to the putative violating component.")),
                    Paragraph(Text(
                        "The score tables for representative orders one through eight and nine supply the checked score premises of scores1_checked through scores9_checked. The two order-ten tables supply scores10First_valid and scores10Last_valid, which scores10_checked combines. Each scores theorem matches the table's edge masks to the catalog and applies checkedScores to transfer the computation to every catalog entry at that order. The minimum theorem passes those representative bounds to small_component_bound for the component transport."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kishore-2026-subcubic-zero-forcing-minimum"),
                    ResolutionKind.Proved)))));
}
