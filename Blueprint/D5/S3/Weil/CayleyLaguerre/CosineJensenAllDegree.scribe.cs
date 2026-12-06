using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.CayleyLaguerre;

internal sealed class CosineJensenAllDegreeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The shift-zero cosine Jensen tower in every nominal degree at least two is hyperbolic exactly at the closed exponential bound.",
        H("The cosine Jensen criterion from degree two"),
        Blocks(Describe.Lean(
            DescribeId.Create("all-shift-zero-cosine-jensen-iff"),
            DeclarationHandle.Create("D5/S3/Weil/CayleyLaguerre/CosineJensenAllDegree.all_shift_zero_cosine_jensen_iff"),
            H("The tower from degree two recovers the constant mode"),
            StatementSource.FromAuthor(AllDegreeFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Write A=exp(t)>0. The function jet(c,t) consists of the full Taylor "
                    + "derivatives at zero of A cos(z)+c, and J denotes the native Jensen "
                    + "polynomial. The complete family of shift-zero rows J(m+1,0), for "
                    + "all positive integers m, thus every nominal degree at least two, "
                    + "is hyperbolic exactly when |c|<=A. The nominal degree is the "
                    + "degree parameter in J and need not equal the polynomial's actual degree. "
                    + "The backward heat sign is fixed by the family exp(t) cos(z)+c, "
                    + "whose time derivative is the negative of its second spatial derivative.")),
                Paragraph(Text(
                    "The single-row secant criterion gives -A<=c and "
                    + "c cos(pi/m)^m<=A. Its m=1 case supplies only the lower bound. "
                    + "To prove the upper bound, suppose c>A and choose m>=3 with "
                    + "m>c pi^2/(2(c-A)). The cosine Taylor bound and Bernoulli's inequality "
                    + "give cos(pi/m)^m>=1-pi^2/(2m). Multiplication by c then contradicts "
                    + "the single-row upper bound. This argument uses a finite degree "
                    + "depending on the excess constant mode.")),
                Paragraph(Text(
                    "Conversely, |cos(pi/m)^m|<=1 for every m. Thus |c|<=A implies "
                    + "c cos(pi/m)^m<=A and -A<=c, so every row is hyperbolic, including "
                    + "the endpoints c=+A and c=-A. The lower-degree degeneracy of odd "
                    + "Jensen rows is already included in the single-row classification.")),
                Paragraph(Text(
                    "The positive-shift cosine counterexample has c=exp(t) cosh(y) "
                    + "with y nonzero. Its positive-degree positive-shift rows are "
                    + "hyperbolic, while |c|>exp(t) forces failure at a shift-zero row. "
                    + "This criterion concerns the cosine heat model and uses no "
                    + "assumption about zeta zeros."))),
            DescribeRole.Theorem))));

    private static Formula All(string name, Formula domain, Formula body) =>
        Seq(Forall, Sp, F.Id(name), InMacro, Sp, domain, Comma, Sp, body);

    private static Formula Call(string name, params Formula[] args)
    {
        Formula joined = args[0];
        for (var i = 1; i < args.Length; i++) joined = Seq(joined, Comma, Sp, args[i]);
        return Seq(Operatorname, Grp(F.Id(name)), Open, joined, Close);
    }

    private static Formula AllDegreeFormula()
    {
        var c = F.Id("c"); var t = F.Id("t"); var m = F.Id("m");
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var natural = Seq(Mathbb, Grp(F.Id("N")));
        var row = Call("Hyperbolic", Call("J", Call("jet", c, t), Seq(m, Plus, D(1)), D(0)));
        var tower = All("m", natural, Seq(D(0), Sp, Lt, Sp, m, Sp, Rightarrow, Sp, row));
        return Disp(All("c", real, All("t", real, Seq(Open, tower, Close, Sp, Iff, Sp,
            Call("abs", c), Sp, Leq, Sp, Call("exp", t)))));
    }
}
