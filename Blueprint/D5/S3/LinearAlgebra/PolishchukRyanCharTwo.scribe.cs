using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class PolishchukRyanCharTwoDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/PolishchukRyanCharTwo";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/polishchukryan2026almostinvariant");
    private static readonly LibraryNoteRef Zarhin =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/zarhin2002hyperelliptic");
    private static readonly LibraryNoteRef Mortimer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/mortimer1980modular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A projective permutation orbit forces quadratic reverse distance in characteristic two.",
        H("A quadratic one-sided bound in characteristic two"),
        Blocks(
            Paragraph(Text("For finite-dimensional subspaces U and Z, d(U,Z) is dim U minus "
                + "dim(U ∩ Z). The order of the arguments determines which dimension is lost.")),
            Entry("charTwo_one_sided_lower_bound", "The exact orbit and invariant witness",
                "For every characteristic-two division ring K and odd prime power q there is a "
                + "finite group acting by coordinate permutations and a single orbit with at "
                + "least two distinct members. Each member has dimension q². The directed "
                + "distance between any ordered pair of distinct members is q. The zero "
                + "subspace is invariant and has distance zero into each member. Every "
                + "invariant W with distance at most q into each member has reverse distance "
                + "exactly q² from each member."),
            Paragraph(Text("The orbit consists of the spaces of functions on projective points "
                + "that vanish on a line. Each line has q+1 points, and distinct lines meet "
                + "in one point. If W contains a nonconstant vector, double transitivity places "
                + "unequal coordinates in the affine chart. Translation differences and the "
                + "even sum over the nonzero elements of the quadratic extension produce a "
                + "coordinate difference in W. Double transitivity supplies all differences. "
                + "Their restrictions span the functions on a line, forcing distance q+1 "
                + "into its vanishing space. Thus each permitted W consists of constant "
                + "vectors and intersects every orbit member trivially.")),
            Paragraph(Text("Zarhin's Lemma 3.16, citing Mortimer's Table 1, gives absolute "
                + "simplicity of the characteristic-two projective permutation heart over F₂ "
                + "for PSL and odd field order. The coordinate proof here gives the restriction "
                + "ranks over characteristic-two division rings.")),
            Entry("charTwo_one_sided_bound_ge_sq", "The lower bound for every valid function",
                "For a uniform one-sided bound f on finite-group orbits in finite-dimensional "
                + "spaces over K, f(q) is at least q² for every odd prime power q."),
            Describe.Lean(DescribeId.Create("polishchuk-ryan-no-affine-bound"),
                DeclarationHandle.Create(Module + ".charTwo_one_sided_not_affine_linear"),
                H("No uniform affine-linear bound"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The odd prime powers 3ⁿ are unbounded. For each pair of "
                    + "natural coefficients a and b, the exact lower bound exceeds aq+b for "
                    + "some q in this family."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("polishchuk-ryan-2026-characteristic-two"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Entry(string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source, Zarhin, Mortimer), Blocks(Paragraph(Text(text))),
            DescribeRole.Theorem);
}
