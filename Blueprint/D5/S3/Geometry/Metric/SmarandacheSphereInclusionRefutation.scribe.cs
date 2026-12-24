using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Metric;

internal sealed class SmarandacheSphereInclusionRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/Metric/SmarandacheSphereInclusionRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/smarandache2010ninegeometry");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A point on the proposed sphere requires tangent contact at every possible common point.",
        H("Smarandache's Open Problem 9.2 sphere inclusion"),
        Blocks(
            Definition("Point3", "Euclidean three-space", "Points have three real Cartesian coordinates."),
            Definition("distSq", "Squared Euclidean distance",
                "Sum the squares of the three coordinate differences. Equality to a positive squared "
                + "radius specifies membership in a sphere surface."),
            Definition("linePoint", "Line through a common point and the candidate",
                "For distinct points A and X, the parameter t ranges over all reals in A + t(X − A). "
                + "In the claim A belongs to the common circle and X is outside it, so they are distinct."),
            Definition("divisionPoint", "Internal division",
                "For P ≠ Q and k > 0, the point (P + kQ)/(1 + k) lies between the endpoints. "
                + "Its distances from P and Q are respectively k/(1 + k) and 1/(1 + k) times |P − Q|. "
                + "The same formula places O between the sphere centers."),
            Definition("onCommon", "Common sphere surface points",
                "Subtracting the two squared-distance equations confines the intersection to an affine "
                + "plane perpendicular to the line of centers. The section of the first sphere in this "
                + "plane is a circle of positive radius when it contains two distinct points. Every point "
                + "in the circle has the same distance to O on the line of centers."),
            Definition("claim", "The full sphere-surface inclusion",
                "For every pair of distinct centers, positive squared radii, and positive k, assume two "
                + "distinct points lie on both surfaces. For any common point A₀, take any X outside "
                + "the common circle with |X − O|² = |A₀ − O|². The inclusion requires a common point A "
                + "and points M₁ and M₂ on the respective sphere surfaces on one line through A. Each "
                + "Mᵢ differs from A, the segment has distinct endpoints, and X internally divides it "
                + "in the ratio k. Internal division puts X on that line, so the entire line is "
                + "parametrized by A and X. A₀ fixes the candidate radius, and A can be any common point."),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Refutation by tangent contact"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take O₁ = (0,0,0), O₂ = (2,0,0), both squared radii equal to 2, "
                        + "and k = 1. The common points (1,1,0) and (1,0,1) are distinct. The candidate "
                        + "sphere has center (1,0,0) and radius 1. Its point X = (2,0,0) is outside the "
                        + "common circle.")),
                    Paragraph(Text("Subtract the sphere equations to obtain A = (1,b,c) with "
                        + "b² + c² = 1 for every possible common point. The squared distance from "
                        + "A + t(X − A) to O₁ is (1 + t)² + (1 − t)²(b² + c²) = 2 + 2t². "
                        + "Membership in the first sphere forces t = 0 and M₁ = A, contrary to "
                        + "the source's requirement of an “other” intersection.")),
                    Paragraph(Text("This proof formalizes the symmetric counterexample previously established by "
                        + "@aghilliotti in `SmarandacheSphere.symmetric_poles` (ARXM-30156). "
                        + "The [problem dossier](../../../../../Problems/smarandache-2010-sphere-inclusion-9-2.md#gap) "
                        + "gives the coordinate correspondence. "
                        + "The interpretation that counts a tangent contact twice and the full "
                        + "ratio-division locus are separate questions."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);
}
