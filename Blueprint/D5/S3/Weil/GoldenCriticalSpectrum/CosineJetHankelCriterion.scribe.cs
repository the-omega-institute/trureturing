using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.GoldenCriticalSpectrum;

internal sealed class CosineJetHankelCriterionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A cosine coordinate and its first scale derivative jointly detect the critical line in a finite nonreal spectrum.",
        H("Cosine and Scale-Jet Hankel Criterion"),
        Blocks(Describe.Lean(
            DescribeId.Create("paired-cosine-jet-hankel-critical-or-real"),
            DeclarationHandle.Create("D5/S3/Weil/GoldenCriticalSpectrum/CosineJetHankelCriterion.cosine_jet_energy_and_hankel_criterion"),
            H("Quantitative node separation and paired moment positivity"),
            StatementSource.FromAuthor(Criterion()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "For any natural d, let rho enumerate d complex points, allowing repetitions, and suppose its finite support is closed under conjugation. "
                    + "Let t be any nonzero real number. Write Gamma(rho)=-i(rho-1/2), C(z)=2 cos(z), and J(z)=d/du C(uz) at u=1, so J(z)=-2z sin(z). "
                    + "H(t,rho) is the normalized d by d Newton-Hankel matrix of the nodes C(t Gamma(rho(j))); K(t,rho) uses J(t Gamma(rho(j))) instead. "
                    + "For d>0 its entry H_ab is (1/d) times the sum over j of Re(C(t Gamma(rho(j)))^(a+b)); K_ab uses J in place of C. The real part is taken after the complex power, counting repeated entries separately. For d=0 both matrices are empty. "
                    + "ConjugationStable in the formula means closure of the finite support, and PSD means positive semidefinite. No equality of conjugate multiplicities is required.")),
                Paragraph(Text(
                    "For z=x+iy, put A=Im C(z) and B=Im J(z). The estimate 4 x^2 y^2 <= (x^2+1+cosh(y)^2)(A^2+B^2) implies that joint reality forces z onto one of the two axes. "
                    + "Conversely, substituting x=0 or y=0 in A=-2 sin(x) sinh(y) and B=-2(x cos(x) sinh(y)+y sin(x) cosh(y)) makes both imaginary parts vanish. "
                    + "To obtain the estimate when y is nonzero, set r=y cosh(y)/sinh(y). Then |r|<=cosh(y), while x^2 A^2+(B-rA)^2=4x^2 sinh(y)^2. "
                    + "Two-dimensional Cauchy-Schwarz and |y|<=|sinh(y)| give the bound. The case y=0 follows directly. "
                    + "EnergyBound(t,rho,j) in the displayed conclusion is exactly this inequality at z=t Gamma(rho(j)). It is returned for every node, including when either matrix fails to be positive semidefinite.")),
                Paragraph(Text(
                    "Both node lists have conjugation-stable support because C and J are even and commute with conjugation. The Newton-Hankel real-root criterion therefore applies to each list. "
                    + "Since t is nonzero, the two-axis alternative for t Gamma(rho(j)) is exactly Re rho(j)=1/2 or Im rho(j)=0. "
                    + "For a spectrum without real points this is critical-line location. A single cosine list can hide off-critical points whenever its real phase is a nonzero integer multiple of pi; the derivative list detects those points.")),
                Paragraph(Text(
                    "The next boundary examples are manual calculations. The nonzero scale and support symmetry cannot be omitted. At t=0, the conjugate pair rho=1+i,1-i gives constant real node lists C=2 and J=0, so both matrices are positive semidefinite although the location condition fails. "
                    + "Without support symmetry, the singleton rho=1+i at t=1 gives two 1 by 1 matrices equal to (1), again with false location condition. "
                    + "The real-axis alternative is also necessary: the singleton rho=0 has real C and J nodes at every real scale, but its real part is not 1/2.")),
                Paragraph(Text(
                    "At the golden sampling period the same criterion applies without requiring a second irrational scale. This is a finite moment criterion. "
                    + "The entries of K are moments of J itself. A single scale derivative of H gives mixed moments instead, and does not supply K; realizing powers of J can require higher derivative data. "
                    + "Realization by common smooth Weil tests and control of the complete zero-sum complement are additional requirements; the criterion asserts neither complete Weil positivity nor an independent proof of RH."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] arguments)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (var i = 0; i < arguments.Length; i++)
        {
            if (i > 0) items.Add(Comma);
            items.Add(arguments[i]);
        }
        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, F.Id(name), Colon, Sp, type, Comma, Sp, body);

    private static Formula Criterion()
    {
        Formula d = F.Id("d"), rho = F.Id("rho"), t = F.Id("t"), j = F.Id("j");
        Formula nats = Seq(Mathbb, Grp(F.Id("N")));
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula complexes = Seq(Mathbb, Grp(F.Id("C")));
        Formula fin = Call("Fin", d);
        Formula point = Call("rho", j);
        Formula axes = Seq(Call("Re", point), Sp, Eq, Sp, Frac, Grp(D(1)), Grp(D(2)),
            Sp, Lor, Sp, Call("Im", point), Sp, Eq, Sp, D(0));
        Formula matrices = Seq(Call("PSD", Call("H", t, rho)), Sp, Land, Sp,
            Call("PSD", Call("K", t, rho)));
        Formula energy = All("j", fin, Call("EnergyBound", t, rho, j));
        return Disp(All("d", nats, All("rho", Seq(fin, Sp, To, Sp, complexes),
            All("t", reals, Seq(Open, t, Sp, Neq, Sp, D(0), Sp, Land, Sp,
                Call("ConjugationStable", rho), Close, Sp, Implies, Sp,
                Open, Open, energy, Close, Sp, Land, Sp,
                Open, Open, matrices, Close, Sp, Iff, Sp, All("j", fin, axes), Close, Close)))));
    }
}
