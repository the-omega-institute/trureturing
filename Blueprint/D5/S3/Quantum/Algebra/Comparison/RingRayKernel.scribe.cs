using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Comparison;

internal sealed class RingRayKernelDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/Comparison/RingRayKernel";

    public DocumentDefinition Create()
    {
        Formula x = F.Id("x"), y = F.Id("y"), i = F.Id("i"), two = D(2), kernel = C("K", x, y), proj = C("proj", x);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Over any commutative ring, twice the kernel of the circle orbits of quaternions is the product of the norms plus the dot product of the Hopf images, and the kernel is the squared modulus of the pairing of two complex spinors and the trace of the product of their projections.",
            H("The kernel of circle orbits of quaternions over a commutative ring"),
            Blocks(
                Paragraph(Text("A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. No element of the ring has to be invertible, the number two included, and −1 may be a square.")),
                Paragraph(Text("A quaternion x = x₀ + x₁i + x₂j + x₃k has four coordinates in the ring, |x|² is the sum of their squares and x·y is the dot product. The kernel is K(x, y) = (x·y)² + (x·yi)². The Hopf image is hopf(x) = x i conj(x).")),
                Paragraph(Text("Complex numbers are pairs of ring elements with i² = −1. The spinor of x is the pair spin(x) = (x₀ + x₁i, −x₂ + x₃i). The pairing ⟨x, y⟩ of two spinors is linear in one argument and conjugate linear in the other, and proj(x) is the two by two matrix of the spinor of x times its conjugate transpose, before any division by the squared norm. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("ring-ray-kernel-hopf", "two_ray_kernel_eq_hopf", "Twice the kernel in terms of the Hopf images",
                    All("Quaternions", ["x", "y"], And(Eq(C("re", C("hopf", x)), D(0)), Eq(Norm2(C("hopf", x)), Pow(Paren(Norm2(x)), two)),
                        Eq(Times(two, kernel), Plus(Times(Norm2(x), Norm2(y)), C("dot", C("hopf", x), C("hopf", y)))))),
                    "If two is invertible and both quaternions have norm one, the kernel is one half of 1 plus the dot product of the Hopf images.",
                    "The clauses are Omega.RingQuaternion.hopf_pure, normSq_hopf and two_mul_rayKernel."),
                Law("ring-ray-kernel-spinors", "ray_kernel_eq_spinor_pairing", "The kernel in terms of spinors and projections",
                    All("Quaternions", ["x", "y"], And(Eq(Norm2(C("pairing", C("spin", x), C("spin", y))), kernel),
                        Eq(C("tr", Times(proj, C("proj", y))), kernel))),
                    "The trace is a complex number with imaginary part zero.",
                    "The clauses are Omega.RingQuaternion.normSq_pairing_spinor and trace_projection_mul."),
                Law("ring-spinor-projection", "spinor_projection_laws", "The projection of a spinor",
                    All("Quaternions", ["x"], And(Eq(C("spin", Times(x, i)), Times(i, C("spin", x))), Eq(Pow(proj, F.Id("H")), proj),
                        Eq(C("tr", proj), Norm2(x)), Eq(Pow(proj, two), Times(Norm2(x), proj)))),
                    "The exponent H stands for the conjugate transpose. For a quaternion of norm one the matrix proj(x) is a projection of trace one.",
                    "The clauses are Omega.RingQuaternion.spinor_mul_unitI and projection_spinor."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Norm2(Formula body) => new Formula.Power(new Formula.Absolute(body), D(2));
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
