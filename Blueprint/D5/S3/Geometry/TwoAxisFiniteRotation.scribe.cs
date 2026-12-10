using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry;

internal sealed class TwoAxisFiniteRotationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/TwoAxisFiniteRotation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact finite generation, second-axis costs and transport for two full axis circles.",
        H("Two axis circles and finite rotation words"),
        Blocks(
            Paragraph(Text(
                "The vector space is the original real Euclidean three-space. "
                + "Its Lean carrier is EuclideanSpace over the reals on Fin 3. "
                + "The coordinate equivalence WithLp.toLp and WithLp.ofLp connects "
                + "it to the original Fin 3 to real vector carrier; inner products "
                + "become the original dot product and its norm becomes vnorm. "
                + "Rotations are actual linear isometric equivalences with determinant one. "
                + "The argument combines the classical reflection and sphere-connectedness "
                + "results supplied by Mathlib with an explicit intersection of two latitudes. "
                + "All products below are finite products of actual orthogonal maps.")),
            Node("axis-circle", "axisCircle", "The full circle fixing an axis",
                "For a vector a, the axis circle consists of every orthogonal map "
                + "whose determinant is one and which fixes a. The definition also "
                + "makes sense for a zero axis, although the generation theorem requires "
                + "strictly positive Gram determinant for its two axes.", DescribeRole.Definition),
            Node("finite-word", "IsAxisWord", "Allowed finite words",
                "Every letter of a finite list belongs to the full circle fixing a "
                + "or to the full circle fixing b. Multiplication is composition, "
                + "so a product R times S acts by first applying S and then R.",
                DescribeRole.Definition),
            Node("word-group", "wordGroup", "The algebraic word subgroup",
                "A map belongs to the word subgroup precisely when it equals the "
                + "product of an allowed finite list. The empty list supplies the "
                + "identity, concatenation supplies multiplication, and reversing "
                + "the list of inverse letters supplies inversion.", DescribeRole.Definition),
            Node("exact-generation", "two_axis_finite_word", "Exact generation of all rotations",
                "Let a and b be arbitrary real three-vectors whose squared inner "
                + "product is strictly less than the product of their squared norms. "
                + "Every orthogonal map R of determinant one is the product of a "
                + "finite list with every letter fixing a or b and having determinant one. "
                + "Neither axis is required to have unit norm. After normalization, "
                + "write d for their inner product and q for one minus d squared. "
                + "For every latitude t between d squared and one, an explicit unit "
                + "vector has latitude d about b and latitude t about a. Two circle "
                + "elements therefore reach an entire cap about a. This gives a "
                + "uniform metric neighborhood in its finite-word orbit. Translating "
                + "that neighborhood proves the orbit and its complement open in the "
                + "unit sphere. Connectedness makes the orbit the whole sphere. "
                + "Finally, after matching R on a, the remaining rotation fixes a "
                + "and is itself an allowed letter. The conclusion is equality with "
                + "a finite product, without any limit of words.", DescribeRole.Theorem),
            Node("labeled-word", "IsLabeledAxisWord", "Axis labels on a word",
                "Each letter carries a Boolean label. False assigns it to the first circle, "
                + "and true assigns it to the second. The product composes the maps after "
                + "dropping the labels. The count uses the chosen labels, including for "
                + "a map belonging to both circles.", DescribeRole.Definition),
            RotationCount("sharp-aba-cap", "aba_iff", "The sharp one-block cap",
                "For unit nonparallel axes a and b, put d = ⟨a,b⟩. A proper rotation R can be "
                + "factored as first-circle, second-circle, first-circle precisely when "
                + "⟨a,Ra⟩ ≥ 2d² − 1. Equivalently, the angle from a to Ra is at most "
                + "2 arccos |d|. The spherical triangle inequality gives the bound through "
                + "the acute representative of b. The latitude intersection realizes every "
                + "inner product from 2d² − 1 to 1. Equal-latitude transitivity places the "
                + "image of a, and the residual rotation fixes a."),
            RotationCount("exact-second-axis-count", "second_axis_count",
                "Minimum number of second-axis rotations",
                "In the continuous axis-circle model of Quantum Geometry §16.3, let a and b "
                + "be unit nonparallel axes and R a proper rotation. Put δ = arccos |⟨a,b⟩| "
                + "and β = arccos ⟨a,Ra⟩. Every labeled word for R has at least "
                + "n = ⌈β/(2δ)⌉ second-axis letters. An attaining word has n second-axis "
                + "letters and n + 1 first-axis slots, with identity allowed. "
                + "First-axis letters preserve colatitude and each second-axis letter "
                + "increases it by at most 2δ. To attain the bound, move along a meridian "
                + "in at most n steps of angular size at most 2δ, use the sharp one-block "
                + "factorization for each relative rotation, and combine adjacent first-axis "
                + "factors. A target fixing a has cost zero. A target taking a to −a has "
                + "cost ⌈π/(2δ)⌉, and orthogonal axes give cost one for any target moving a. "
                + "The budget counts only second-axis use. Lowenthal's equal-cost bound "
                + "counts every letter."),
            Node("pair-action", "rotatePair", "Simultaneous rotation of two inputs",
                "A rotation acts on a pair of vector inputs by applying that same "
                + "rotation to each vector. Scalar coordinates can be held fixed as "
                + "parameters of the function evaluated on the pair.", DescribeRole.Definition),
            Node("moving-axis", "moving_axis_invariance", "Fixed outputs under moving-axis transport",
                "Fix a pair p, two axes a and b with strictly positive Gram determinant, "
                + "and a function F on vector pairs with any output type. Suppose that "
                + "at every determinant-one rotated input O p, left rotation by any "
                + "map in either full circle fixing O a or O b preserves F at that "
                + "input. Then every determinant-one rotation R satisfies F(R p)=F(p). "
                + "This is equality of the same outputs; the codomain carries no "
                + "rotation action and needs no topology. To append a fixed-axis "
                + "letter g on the right of the accumulated map O, apply the local "
                + "law to O g O inverse on the left. This conjugate fixes the current "
                + "axis and takes O p exactly to (O g) p. Induction over an exact "
                + "finite word proves the stated equality. For a scalar/vector "
                + "residual this mechanism requires its actual circle laws and "
                + "transported axes, but no continuity of the residual.", DescribeRole.Theorem),
            Paragraph(Text(
                "For the original spin-factor residual, fix real scalars s and t "
                + "and a sign epsilon. The function on vector pairs is "
                + "F(x,y)=D((s,ofLp x),(t,ofLp y)) minus crossD epsilon "
                + "at those same original inputs. The original pair is inserted "
                + "by toLp, and a rotation on raw coordinates is ofLp after R after toLp. "
                + "At an independent pair with (s,t) nonzero, take w=x cross y "
                + "and ell=s x+t y, and choose a=ell+epsilon w and b=ell-epsilon w. "
                + "To apply the transport theorem, the actual local circle laws must "
                + "hold at every rotated input, and the axes there must be O a and "
                + "O b. Under those hypotheses the conclusion preserves this "
                + "same scalar/vector residual for every rotation. The function "
                + "D remains the same total relation throughout the application.")))));

    private static DocumentBlock Node(string id, string declaration, string title,
        string prose, DescribeRole role) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);

    private static DocumentBlock RotationCount(string id, string declaration, string title,
        string prose) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/LieTheory/hamada2014twoaxisrotations"),
                LibraryNoteRef.Create("D5/L/LieTheory/omegainstitute2026quantumgeometry")),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
