using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.LymRankThree;

internal sealed class LymRankThreeResultDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/LymRankThree/Result";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/hornpaprzyckiwalsh2026lym");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "The minimum LYM weight for maximal antichains of rank at most three tends to one half.",
            "unbounded-symbolic-proof"),
        H("The limiting minimum at rank three"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("minimum-lym-weight"),
                DeclarationHandle.Create(Module + ".minLymWeight"),
                H("The minimum on a finite ground set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "Take the minimum of the LYM weight over all maximal antichains of rank at most three."
                        + " There are finitely many families and the family consisting of the empty set is admissible,"
                        + " so the minimum exists and is attained."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rank-three-limit"),
                DeclarationHandle.Create(Module + ".tendsto_minLymWeight_fin"),
                H("The rank-three minimum tends to one half"),
                StatementSource.FromAuthor(LimitStatement()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(DefinitionDsl.Text(
                        "For ground set Fin N, the attained minimum converges to 1/2 as N tends to infinity. This"
                        + " resolves the K = 3 subproblem of Horn, Paprzycki and Walsh, §6, Question 3.")),
                    Paragraph(DefinitionDsl.Text(
                        "For N ≥ 3 the minimum lies between 1/2 − 1/N and 1/2 + 3/(N − 2). The uniform lower bound"
                        + " covers families that contain one or more singleton members. For the upper bound, relabel"
                        + " the balanced construction with n = N − 1 to Fin N. Both errors tend to zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("horn-paprzycki-walsh-lym-rank-three"), ResolutionKind.Proved)))));

    private static Formula LimitStatement() => Disp(Seq(
        Operatorname, Grp(F.Id("Tendsto")), Sp,
        Open, LambdaLower, Sp, F.Id("N"), Sp, Mapsto, Sp,
        Operatorname, Grp(F.Id("minLymWeight")), Open,
        Operatorname, Grp(F.Id("Fin")), Sp, F.Id("N"), Close, Close, Sp,
        Operatorname, Grp(F.Id("atTop")), Sp,
        Open, Mathcal, Grp(F.Id("N")), Open, Frac, Grp(D(1)), Grp(D(2)), Close, Close));
}
