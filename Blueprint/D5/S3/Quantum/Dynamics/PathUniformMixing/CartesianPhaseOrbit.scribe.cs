using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class CartesianPhaseOrbitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianPhaseOrbit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The joint positive-time closure is the product of the positive-mode torus and the folded phase torus.",
        H("The common positive-time phase closure"),
        Blocks(
            Describe.Lean(DescribeId.Create("closure-positive-joint-phase-orbit"),
                DeclarationHandle.Create(Prefix + "closure_positive_joint_phaseOrbit"),
                H("Product of the marginal closures"),
                StatementSource.FromAuthor(Disp(JointClosure())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a be a natural number and p an odd prime. The left orbit L uses positiveFrequency on PositiveIndex(2^a). The right orbit R is phaseOrbit(p²) on the signed even-mode index type. The circle exponential sends a real angle θ to exp(iθ), with i the imaginary unit. The orbit images in both equalities are restricted to the strictly positive real times, with one common time in each joint pair.")),
                    Paragraph(Ref("D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.mixed_integer_relation_iff"), Text(" splits the relations between the frequency lists. Each integer character trivial along the joint orbit is therefore trivial separately on the two marginal closures. The character description of a real phase orbit identifies the joint closure with their product. The left factor is a full torus and the right factor has product one in each nonzero folded residue block.")),
                    Paragraph(Text("For p = 3, write θₗ = 2 cos(πl/9) for the one-based adjacency modes of P₈. The signed even-mode frequency at label j is βⱼ = θ₂ⱼ = 2 cos(2πj/9), for 1 ≤ j ≤ 4. In that order the frequencies are (θ₂, θ₄, −θ₃, −θ₁). Viren’s P₈ sign example uses θ₁ = θ₂ + θ₄, which gives β₁ + β₂ + β₄ = 0. The nonzero folded residue block is {1, 2, 4}. Label 3 has folded residue zero and frequency β₃ = −θ₃ = −1. [Viren, §7, P₈ sign example](https://arxiv.org/html/2612.12347v1#S7.p2.1)"))),
                DescribeRole.Theorem))));

    private static Formula JointClosure()
    {
        Formula a = F.Id("a"), p = F.Id("p"), t = F.Id("t"), i = F.Id("i");
        Formula leftModulus = new Formula.Power(D(2), a);
        Formula rightModulus = new Formula.Power(p, D(2));
        Formula leftIndices = Call("PositiveIndex", leftModulus);
        Formula left = Call("L", t), right = Call("R", t);
        Formula circle = Seq(Mathbb, Grp(F.Id("T")));
        Formula fullTorus = new Formula.Power(circle, leftIndices);
        Formula foldedTorus = Call("foldedPhaseTorus", rightModulus, p);
        Formula joint = Closure(Seq(Open, left, Comma, Sp, right, Close), t);

        return new Formula.Aligned([
            Seq(a, Comma, Sp, p, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Quad, Sp,
                Call("Prime", p), Sp, Land, Sp, Call("Odd", p)),
            Seq(Call("L", t, i), Sp, Eq, Sp,
                Call("expCircle", Seq(Call("positiveFrequency", leftModulus, i), Sp, t)), Comma, Quad, Sp,
                right, Sp, Eq, Sp, Call("phaseOrbit", rightModulus, t)),
            Seq(Longrightarrow, Sp, joint, Sp, Eq, Sp, Closure(left, t), Sp, Times, Sp, Closure(right, t)),
            Seq(Land, Sp, joint, Sp, Eq, Sp, fullTorus, Sp, Times, Sp, foldedTorus)]);
    }

    private static Formula Closure(Formula point, Formula time) =>
        Call("closure", Seq(OpenBrace, point, Sp, Mid, Sp, time, Sp, InMacro, Sp,
            Mathbb, Grp(F.Id("R")), Comma, Sp, time, Sp, Gt, Sp, D(0), CloseBrace));
}
