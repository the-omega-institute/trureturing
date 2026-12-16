using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Geometry;

internal sealed class WhiddenQuestion11RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Geometry/WhiddenQuestion11Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/whidden2026latticepoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two full-dimensional lattice polytopes with interior lattice points have a hollow integral Minkowski midpoint.",
        H("Whidden’s Question 1.1 on interior lattice points"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("whidden-question-1-1-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The universal assertion in Question 1.1"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Question 1.1 in §1, p. 1 asks whether integrality of a Minkowski convex combination preserves the existence of an interior lattice point. "
                    + "The claim ranges over every ambient dimension d, every nonempty finite family of integral polytopes in ℝᵈ and every real weight vector in [0,1] with sum one. "
                    + "An integral polytope is the convex hull of a nonempty finite set of lattice points. The combination contains every sum Σᵢ wᵢpᵢ formed by choosing pᵢ from the corresponding summand. "
                    + "If every summand has an ambient interior lattice point and the combination is integral, the claim asserts that the combination also has an ambient interior lattice point."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("whidden-question-1-1-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A hollow integral midpoint in dimension six"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For a = 0, 1, 2, let Qₐ consist of (t,z,x₁,x₂,y₁,y₂) satisfying 0 ≤ t ≤ 4, t ≤ 2z ≤ t + 2, "
                        + "x₁,x₂,y₁,y₂ ≥ 0, x₁ + x₂ ≤ t + a and y₁ + y₂ ≤ 6 − t − a. "
                        + "At each height, the section is a unit interval times two triangles of scales t + a and 6 − t − a. The parametrization uses the corresponding standard simplices, including a collapsed triangle when its scale is zero. "
                        + "Holding the simplex coordinates fixed and interpolating in t expresses every section point using the two endpoint sections. At t = 0 and t = 4 the affine images of products of simplex vertices are lattice points. Thus each Qₐ is integral.")),
                    Paragraph(Text(
                        "Averaging the inequalities gives (Q₀ + Q₂)/2 ⊆ Q₁. For the reverse inclusion, represent a point in Q₁ by its height and simplex coordinates and use those same parameters in Q₀ and Q₂. The section formula is affine in a with t and the parameters fixed, so the two lifts average to the given point.")),
                    Paragraph(Text(
                        "The points (3,2,1,1,1,1), (2,3/2,1,1,1,1) and (1,1,1,1,1,1) in Q₀, Q₁ and Q₂ respectively each admit an ambient open ball of sup radius 1/4. "
                        + "The first and third centers are lattice points. At any interior point, perturbing individual coordinates forces the slab and triangle inequalities used below to be strict. "
                        + "For integer coordinates the four positive triangle coordinates force t + a ≥ 3 and 6 − t − a ≥ 3, hence t + a = 3. "
                        + "The open slab forces 2z = t + 1. In Q₁ this gives t = 2 and 2z = 3, a contradiction. "
                        + "All three polytopes are full-dimensional, so the same example applies with relative interiors."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("whidden-2026-question-1-1"),
                    ResolutionKind.Refuted)))));
}
