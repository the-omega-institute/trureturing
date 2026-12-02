using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators;

internal sealed class GammaDirectionalSchurDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/HilbertOperators/GammaDirectionalSchur";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A lower bound on the change of coordinates controls the complete signed Schur error.",
        H("Directional Schur bounds from zero cell means"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("directional-schur-positivity"),
                DeclarationHandle.Create(Owner + ".nonnegative_of_directional_schur_bound"),
                H("The joint retained Gram certifies the full form"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let B and K be symmetric linear maps on a real or complex inner-product space. "
                        + "The diagonal energy of K is bounded below by −beta times the squared norm. "
                        + "The retained space is the image under B of a subspace S and admits "
                        + "orthogonal projection. "
                        + "Whenever Bw is orthogonal to S, the squared norm of w is at least "
                        + "tau times the squared norm of Bw. Assume beta < tau.")),
                    Paragraph(Text(
                        "Write z as a retained part v and an orthogonal part w. Orthogonality of "
                        + "w to BS gives orthogonality of Bw to S by symmetry of B. "
                        + "The diagonal energy on w is therefore bounded below by "
                        + "(tau − beta) times the squared norm of Bw. The complete mixed term "
                        + "pairs Bw with the single vector R(x) + KBv. Completing the scalar square "
                        + "bounds its cost by the squared norm of that vector divided by tau − beta.")),
                    Paragraph(Text(
                        "A retained coordinate y in S gives v = By. The test uses the vector "
                        + "B²y and the pairing of y with B²y, so in the Gamma application only solves "
                        + "with the positive Gamma operator enter the retained data. The hypothesis "
                        + "checks the joint coarse and retained form after subtracting the complete "
                        + "coupling cost. The conclusion is nonnegativity for all coarse inputs "
                        + "and all normalized complement vectors. When S is finite-dimensional, "
                        + "the retained vector space in this test is finite-dimensional.")),
                    Paragraph(Text(
                        "In the length-ten CM setting, the original zero-cell-mean estimate supplies "
                        + "the premise on Bw. The Gamma operator realization, verified norms of the "
                        + "actual signed perturbation, and acceptance of the concrete retained form "
                        + "belong to that application."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("directional-schur-budget"),
                DeclarationHandle.Create(Owner + ".directional_schur_budget_of_uniform_gap"),
                H("A uniform gap bounds the retained debit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If the full normalized form has a uniform gap, an explicit sufficient "
                        + "floor for the original complement makes the retained test pass. "
                        + "The norm bounds rho for R, kappa for K and gamma for B bound the squared "
                        + "joint coupling by (rho² + (kappa gamma)²) times the sum of the squared "
                        + "coarse and retained norms. Divide this budget by tau − beta and compare "
                        + "it with the gap. Along a family with tau tending to infinity, beta bounded "
                        + "above, rho, kappa and gamma bounded above, and the gap bounded below "
                        + "by a positive constant, the comparison eventually holds."))),
                DescribeRole.Theorem))));
}
