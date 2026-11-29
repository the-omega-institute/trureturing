using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class CosineJensenSecantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two closed signed bounds exactly characterize the native shift-zero cosine Jensen rows.",
        H("The Closed Secant Classification of Cosine Jensen Polynomials"),
        Blocks(Describe.Lean(
            DescribeId.Create("cosine-jensen-secant-hyperbolic"),
            DeclarationHandle.Create(
                "D5/S3/Weil/CayleyLaguerre/CosineJensenSecant.cosine_jensen_secant_hyperbolic"),
            H("The closed threshold is sufficient in every degree"),
            StatementSource.FromAuthor(SufficiencyFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Here c and t are real, m is a natural number, and jet(c,t) denotes the full "
                    + "Taylor derivatives at zero of exp(t) cos(z)+c. The notation "
                    + "J(jet(c,t),d,n) is its native binomial Jensen polynomial. Hyperbolicity "
                    + "means that every zero of its complexification "
                    + "is real. For m>=3, a sufficient parameter range is c>=-exp(t) and "
                    + "c/exp(t) at most sec(pi/m) to the power m. Equality is included, so repeated real roots "
                    + "and the degree drop in odd rows require no perturbation argument.")),
                Paragraph(Text(
                    "Put p=J(m+1,0) and q=J(m,1). The binomial coefficient identities give "
                    + "p(z)-(z+i)q(z)=exp(t)(1+i*z)^m+c. If this expression vanishes, "
                    + "w=1+i*z satisfies w^m=-c/exp(t). For c>0, its principal argument has absolute "
                    + "value at least pi/m: otherwise the cosine of m times that argument "
                    + "would be strictly greater than minus one. Monotonicity of cosine "
                    + "then gives Re(w) at most norm(w) cos(pi/m). The assumed cutoff bounds the mth power of norm(w) cos(pi/m) by one, "
                    + "which forces Re(w)<=1, "
                    + "hence Im(z)>=0. For -exp(t)<=c<=0, the norm-power identity directly "
                    + "gives norm(w)<=1 and the same enclosure. The polar companion theorem "
                    + "now gives hyperbolicity of p. The condition m>0 excludes the zero "
                    + "polynomial at m=0 and c=-exp(t).")),
                Paragraph(Text(
                    "This is an unconditional finite-degree criterion for the cosine heat model. "
                    + "It proves sufficiency of the secant bound, without enumerating the roots "
                    + "of a power equation. The classification below establishes necessity. The actual theta source "
                    + "and real-zero preservation for that source are separate questions. "
                    + "The model exp(t) cos(z)+c is discussed by Newman and Wu in section 3.2.1 "
                    + "of Constants of de Bruijn-Newman type in analytic number theory and "
                    + "statistical physics (https://arxiv.org/abs/1901.06596). No mathematical "
                    + "priority is asserted for the criterion.")),
                Paragraph(Text(
                    "The strict secant threshold is classical in cyclic feedback stability. "
                    + "Arcak and Sontag, Diagonal stability of a class of cyclic systems and "
                    + "its connection with the secant criterion, Automatica 42 (2006), "
                    + "1531-1537, equations (2)-(3), give this threshold for cyclic matrices. "
                    + "With equal diagonal rates their characteristic polynomial becomes "
                    + "(1+s)^m+c/exp(t); substituting s=i*z identifies the strict half-plane "
                    + "condition. The argument above includes its closed boundary and connects "
                    + "it to the full Taylor Jensen row. The published text is available at "
                    + "https://sontaglab.org/FTPDIR/arcak_sontag_automatica06.pdf "
                    + "(doi:10.1016/j.automatica.2006.04.009)."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cosine-jensen-secant-iff"),
                DeclarationHandle.Create(
                    "D5/S3/Weil/CayleyLaguerre/CosineJensenSecant.cosine_jensen_secant_iff"),
                H("The exact closed criterion for every positive degree parameter"),
                StatementSource.FromAuthor(ClassificationFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Write jet(c,t) for the full Taylor derivatives of exp(t) cos(z)+c at zero. "
                        + "For each positive integer m, the native shift-zero Taylor Jensen row "
                        + "J(m+1,0) is hyperbolic exactly under the two displayed signed bounds. "
                        + "For m=1 the second bound repeats c>=-exp(t); for m=2 its cosine factor "
                        + "vanishes and only the lower bound remains. For m>=3 the positive "
                        + "upper cutoff is exp(t) sec(pi/m)^m. Both endpoints are included. "
                        + "The case m=0 is excluded: c=-exp(t) makes the row the zero polynomial, "
                        + "which is not hyperbolic under the evaluation-zero definition.")),
                    Paragraph(Text(
                        "The identity p'=(m+1)q identifies q=J(m,1) as the actual normalized "
                        + "derivative of p=J(m+1,0). Its degree is at most m+1, even when the "
                        + "top odd Taylor coefficient vanishes. The real degree-cap polar theorem "
                        + "therefore shows that hyperbolicity of p encloses every zero of "
                        + "E(z)=exp(t)(1+i*z)^m+c in the closed upper half-plane.")),
                    Paragraph(Text(
                        "Write A=exp(t). If c<0, choose r>=0 with r^m=-c/A and put z=(1-r)i. "
                        + "Then E(z)=0, so 1-r>=0 and -c/A<=1. This forces c>=-A. "
                        + "For c>0 choose r>0 with r^m=c/A and set "
                        + "w=r(cos(pi/m)+i sin(pi/m)), z=-i(w-1). The power identity w^m=-c/A "
                        + "again gives E(z)=0, hence r cos(pi/m)<=1. For m>=2 the cosine is "
                        + "nonnegative, and raising to the mth power gives the upper bound. "
                        + "For c<=0 this bound is automatic when m>=2; the m=1 case follows "
                        + "from the lower bound. The sufficient direction is the closed secant "
                        + "criterion above. This proof neither assumes RH nor supplies the "
                        + "corresponding parameter inequalities for the actual theta heat source."))),
                DescribeRole.Theorem))));

    private static Formula All(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, F.Id(name), InMacro, Sp, domain, Comma, Sp, body);

    private static Formula SufficiencyFormula()
    {
        var c = F.Id("c"); var t = F.Id("t"); var m = F.Id("m");
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var natural = Seq(Mathbb, Grp(F.Id("N")));
        var row = Call("J", Call("jet", c, t), Seq(m, Plus, D(1)), D(0));
        return Disp(All("c", real, All("t", real, All("m", natural,
            Seq(Open, Minus, Call("exp", t), Sp, Leq, Sp, c,
                Sp, Land, Sp, D(0), Sp, Lt, Sp, m,
                Sp, Land, Sp, c, Sp, Pow(Call("cos", Divide(Pi, m)), m),
                Sp, Leq, Sp, Call("exp", t), Close, Sp, Rightarrow, Sp,
                Call("Hyperbolic", row))))));
    }

    private static Formula ClassificationFormula()
    {
        var c = F.Id("c"); var t = F.Id("t"); var m = F.Id("m");
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var natural = Seq(Mathbb, Grp(F.Id("N")));
        var jet = Call("jet", c, t);
        var row = Call("J", jet, Seq(m, Plus, D(1)), D(0));
        return Disp(All("c", real, All("t", real, All("m", natural,
            Seq(D(0), Sp, Lt, Sp, m, Sp, Rightarrow, Sp,
                Open, Call("Hyperbolic", row), Sp, Iff, Sp,
                Open, Minus, Call("exp", t), Sp, Leq, Sp, c,
                Sp, Land, Sp, c, Sp, Pow(Call("cos", Divide(Pi, m)), m),
                Sp, Leq, Sp, Call("exp", t), Close, Close)))));
    }

    private static Formula Pow(Formula a, Formula b) => Seq(a, Caret, Grp(b));
    private static Formula Divide(Formula a, Formula b) => new Formula.Fraction(a, b);

    private static Formula Call(string name, params Formula[] args)
    {
        var joined = args[0];
        for (var i = 1; i < args.Length; i++) joined = Seq(joined, Comma, Sp, args[i]);
        return Seq(Operatorname, Grp(F.Id(name)), Open, joined, Close);
    }
}
