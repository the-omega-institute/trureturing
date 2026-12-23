using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.FractalExcitation;

internal sealed class FractalExcitationLogWeightDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SpinModels/perkovicplacke2026linearconstraints");

    private static Formula Id(string name) => F.Id(name);
    private static Formula Line(params Formula[] parts) =>
        Seq([.. parts.SelectMany((part, i) => i == 0 ? new[] { part } : new[] { Sp, part })]);

    private static Formula Call(string name, params Formula[] arguments) =>
        Seq(Operatorname, Grp(Id(name)), Open,
            Seq([.. arguments.SelectMany((argument, i) =>
                i == 0 ? new[] { argument } : new[] { Comma, Sp, argument })]), Close);

    private static Formula Pow(Formula x, Formula y) => Seq(x, Caret, Grp(y));
    private static Formula LogWeight(Formula value) => Call("log", Call("wt", value));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every fractal generator admits an excitation family whose log flipped-bit weight has order r.",
        H("Exponential flipped-bit growth in Remark 2.11"),
        Blocks(
            Paragraph(Text("Perković and Placke, arXiv:2612.00406v1, Remark 2.11, write ‘Numerically, we observe that there always exists a choice of excitation for which the number of flipped bits in Eᵣ grows exponentially with r.’")),
            Describe.Lean(
                DescribeId.Create("log-weight-per-witness"),
                DeclarationHandle.Create(Owner + "log_weight_isTheta_of_witness"),
                H("The constructed family for each witness grows exponentially"),
                StatementSource.FromAuthor(Disp(Line(LogWeight(Call("E", Id("r"))), Eq, Call("Theta", Id("r"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a fixed witness the eventual lower bound is 2ʳ/(4a) and the upper bound is wt(p)tʳ with t ≥ 2. Taking logs and absorbing the fixed additive terms gives positive lower and upper linear bounds in r."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("remark-2-11"),
                DeclarationHandle.Create(Owner + "remark_2_11_log_weight"),
                H("Every fractal generator admits the claimed excitation"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Line(Exists, Id("e"), Comma, Id("E"), Comma, Neg, Open, Id("e"), InMacro, Call("im", Id("H")), Close),
                    Line(Land, Open, Forall, Id("r"), Comma, Call("H", Call("E", Id("r"))), Eq,
                        Pow(Id("f"), Pow(D(2), Id("r"))), Cdot, Id("e"), Close),
                    Line(Land, LogWeight(Call("E", Id("r"))), Eq, Call("Theta", Id("r")))
                ]))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Choose p and e from Definition 2.4 and use the Appendix C family Eᵣ = f^(2ʳ−1) • p. The result includes the complete Laurent-polynomial syndrome identity at every r and the asymptotic statement about labelled flip counts."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("perkovic-placke-2026-remark-2-11"),
                    ResolutionKind.Proved)))));
}
