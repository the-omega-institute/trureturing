using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.DecisionTrees;

internal sealed class ConditionedPermutationRecoveryDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/DecisionTrees/ConditionedPermutationRecovery.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Under the stated fiber bounds, a determinate permutation forces a two-color cover of the residual rows. Forgetting the image at b gives exactly three legal answer labels and at most two determinate ones.",
        H("Conditional colors of one finite permutation"),
        Blocks(
            Paragraph(Text("Fix label maps F and G on a finite n-point carrier. Choose distinct addresses a, b and c, and choose t different from c. A permutation p is legal when F(pa) differs from G(pt) and F(pb) differs from G(pc). A legal permutation is determinate when fixing pa, pb and the label G(pt) determines the answer G(pc) among all legal permutations. The bounds on single-color and two-color fibers are written additively in Lean.")),
            Describe.Lean(DescribeId.Create("conditioned-permutation-cover"),
                DeclarationHandle.Create(Owner + "determinate_iff"), H("Determinate permutations and two-color covers"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume each two-color union under G contains at most n−3 points. Determinacy is equivalent to legality, t distinct from a and b, and the two G fibers for F(pb) and G(pc) covering exactly the complement of the three rows pa, pb and pt. Varying the answer while fixing those three images gives the cover, and the cap forces equality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conditioned-permutation-legal-answers"),
                DeclarationHandle.Create(Owner + "legal_answers"), H("Answers among legal permutations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Along with the G two-color bound, assume the F fibers at the two labels F(pb) and G(pb) each have size at most n−4. For a determinate p, fixing only pa and G(pt) gives exactly the three distinct possible labels F(pb), G(pc) and G(pb) among legal permutations."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("conditioned-permutation-determinate-answers"),
                DeclarationHandle.Create(Owner + "determinate_answers"), H("Answers among determinate permutations"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two bounds on G suffice for the determinate answer set. At the same coarser observation the original answer G(pc) always occurs. The only additional answer is F(pb), and it occurs exactly when G(pb) equals G(pt) and F(pt) equals G(pc). Every determinately different answer exchanges the two images at b and t."))),
                DescribeRole.Theorem)),
        []));
}
