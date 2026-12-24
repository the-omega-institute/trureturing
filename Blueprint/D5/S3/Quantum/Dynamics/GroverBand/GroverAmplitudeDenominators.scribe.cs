using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.GroverBand;

internal sealed class GroverAmplitudeDenominatorsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reduced denominators of the Grover amplitudes and the rational marked fractions with certain hits, certain misses or repeated success probabilities.",
        H("Denominators of the Grover success amplitudes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("grover-amplitude-denominators"),
                DeclarationHandle.Create("D5/S3/Quantum/Dynamics/GroverBand/GroverAmplitudeDenominators.grover_amplitude_denominators"),
                H("The denominator after t steps is a t-th power"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Computability/diao2010groverexactness")),
                Blocks(
                    Paragraph(Text(
                        "Here lambda is the rational initial success probability, such as the fraction M/N of marked items, "
                        + "and P(t) is the success probability after t Grover steps. The number D is the reduced denominator of 4 lambda. "
                        + "The rational number W(t) is the amplitude after t steps divided by the initial amplitude. "
                        + "The clause P(t)=1 only for lambda=1/4, apart from the case in which every item is marked, "
                        + "is the exactness theorem of Diao. The proof given here uses denominators only.")),
                    Paragraph(Text(
                        "Put W(0)=1, W(1)=3-4 lambda and W(t+2)=(2-4 lambda)W(t+1)-W(t). The addition formulas for the sine give the "
                        + "amplitude identity by two-step induction. Write 4 lambda=r/D in lowest terms. The integers w(t)=D^t W(t) satisfy "
                        + "w(t+2)=(2D-r)w(t+1)-D^2 w(t), which is congruent to -r w(t+1) modulo D. Hence every w(t) is coprime to D, "
                        + "and the reduced denominator of W(t) is exactly D^t.")),
                    Paragraph(Text(
                        "If D is larger than one, P(s)=P(t) gives W(s)=W(t) or W(s)=-W(t), so D^s=D^t and s=t. "
                        + "An exact hit means lambda W(t)^2=1, that is r w(t)^2=4 D^(2t+1). Then D divides r w(t)^2 and is coprime to it, "
                        + "so D=1. An exact miss gives W(t)=0, whose denominator is one, so again D=1 because W(0) is not zero. "
                        + "The remaining values with D=1 are 0, 1/4, 1/2, 3/4 and 1. At the four nonzero ones W(t)^2 depends only on whether t leaves remainder 1 modulo 3. At lambda=0 the probability is zero at every step.")),
                    Paragraph(Text(
                        "This gives the exact step lists. At lambda=0, 1/2 and 1 the probability is constant, equal to lambda. "
                        + "At lambda=1/4 it is 1 at the steps t=1, 4, 7 and so on, and 1/4 at all other steps. "
                        + "At lambda=3/4 it is 0 at the steps t=1, 4, 7 and so on, and 3/4 at all other steps. "
                        + "Distinctness of the values for D larger than one also follows from Niven's theorem on rational cosines "
                        + "of rational angles, which is available in Mathlib as niven. The content of this module is the denominator law."))),
                DescribeRole.Theorem))));

    private static Formula Call(Formula name, params Formula[] args) => new Formula.Apply(name, [.. args]);

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Quarter(byte numerator, byte denominator) =>
        new Formula.Fraction(D(numerator), D(denominator));

    private static Formula Residue(Formula step) =>
        Seq(step, Sp, Named("mod"), Sp, D(3), Eq, D(1));

    private static Formula Statement()
    {
        var lam = LambdaLower;
        var s = F.Id("s");
        var t = F.Id("t");
        var w = F.Id("W");
        var p = F.Id("P");
        var d = F.Id("D");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var rationals = Seq(Mathbb, Grp(F.Id("Q")));
        var root = Seq(Sqrt, Grp(lam));
        var pt = Call(p, t);
        var wt = Call(w, t);
        var amplitude = Call(Named("sin"), Seq(Open, D(2), t, Plus, D(1), Close, Sp,
            Call(Named("arcsin"), root)));
        var inject = Call(Named("Injective"), p);
        return Disp(new Formula.Aligned([
            Seq(Forall, Sp, lam, Sp, InMacro, Sp, rationals, Comma, Sp, D(0), Sp, Le, Sp, lam, Sp, Le, Sp, D(1),
                Sp, Rightarrow, Sp, Named("let"), Sp, d, Eq, Call(Named("den"), Seq(D(4), lam)), Comma, Sp,
                pt, Eq, Open, amplitude, Close, Caret, Grp(D(2)), Colon),
            Seq(Open, Exists, Sp, w, Colon, Sp, naturals, Sp, To, Sp, rationals, Comma, Sp,
                Forall, Sp, t, Sp, InMacro, Sp, naturals, Comma, Sp,
                Call(Named("den"), wt), Eq, d, Caret, Grp(t), Sp, Land, Sp,
                amplitude, Eq, root, Sp, wt, Sp, Land, Sp, pt, Eq, lam, Sp, wt, Caret, Grp(D(2)), Close, Sp, Land),
            Seq(Open, d, Sp, Neq, Sp, D(1), Sp, Rightarrow, Sp, inject, Sp, Land, Sp,
                Forall, Sp, t, Sp, InMacro, Sp, naturals, Comma, Sp, D(0), Sp, Lt, Sp, pt, Sp, Lt, Sp, D(1), Close, Sp, Land),
            Seq(Open, Forall, Sp, t, Sp, InMacro, Sp, naturals, Comma, Sp, pt, Eq, D(0), Sp, Leftrightarrow, Sp,
                lam, Eq, D(0), Sp, Lor, Sp, Open, lam, Eq, Quarter(3, 4), Sp, Land, Sp, Residue(t), Close, Close, Sp, Land),
            Seq(Open, Forall, Sp, t, Sp, InMacro, Sp, naturals, Comma, Sp, pt, Eq, D(1), Sp, Leftrightarrow, Sp,
                lam, Eq, D(1), Sp, Lor, Sp, Open, lam, Eq, Quarter(1, 4), Sp, Land, Sp, Residue(t), Close, Close, Sp, Land),
            Seq(Open, inject, Sp, Leftrightarrow, Sp, lam, Sp, Neq, Sp, D(0), Sp, Land, Sp,
                lam, Sp, Neq, Sp, Quarter(1, 4), Sp, Land, Sp, lam, Sp, Neq, Sp, Quarter(1, 2), Sp, Land, Sp,
                lam, Sp, Neq, Sp, Quarter(3, 4), Sp, Land, Sp, lam, Sp, Neq, Sp, D(1), Close, Sp, Land),
            Seq(Open, Forall, Sp, s, Comma, Sp, t, Sp, InMacro, Sp, naturals, Comma, Sp, Call(p, s), Eq, pt, Sp,
                Leftrightarrow, Sp, s, Eq, t, Sp, Lor, Sp, lam, Eq, D(0), Sp, Lor, Sp, lam, Eq, Quarter(1, 2), Sp, Lor, Sp,
                lam, Eq, D(1), Sp, Lor, Sp, Open, Open, lam, Eq, Quarter(1, 4), Sp, Lor, Sp, lam, Eq, Quarter(3, 4), Close,
                Sp, Land, Sp, Open, Residue(s), Sp, Leftrightarrow, Sp, Residue(t), Close, Close, Close),
        ]));
    }
}
