using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.PrimeForms.SternBrocot;

internal sealed class ReznickSternDivisibilityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The dyadic Stern divisibility counts modulo 22 and 27 agree.",
        H("Reznick's Stern Divisibility Conjecture"),
        Blocks(Describe.Lean(
            DescribeId.Create("reznick-dyadic-stern-divisibility"),
            DeclarationHandle.Create("D5/S3/PrimeForms/SternBrocot/ReznickSternDivisibility.result"),
            H("Equal dyadic counts modulo 22 and 27"),
            StatementSource.FromAuthor(ResultFormula()),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/RegularSequences/reznick2008stern")),
            Blocks(
                Paragraph(Text(
                    "Reznick poses the equality in Section 1 after equation (15). The count "
                    + "uses every natural index below the dyadic cutoff, including zero. "
                    + "For any positive modulus, the adjacent Stern residues at indices "
                    + "2n and 2n+1 are obtained from (a,b) at n by replacing b or a, "
                    + "respectively, with a+b modulo the modulus.")),
                Paragraph(Text(
                    "Splitting each dyadic index range into even and odd indices turns "
                    + "the divisibility count into the iterated backward sum of the indicator "
                    + "of a zero first residue, starting at the residues of (0,1). The transitions preserve "
                    + "the states where the two residues and the modulus have greatest "
                    + "common divisor one.")),
                Paragraph(Text(
                    "The integer residual of a monic recurrence of order thirteen vanishes "
                    + "on these states for both moduli. Each successive residual is the sum "
                    + "of the previous residual at the two successors, so the relation holds "
                    + "at every depth. The two counts start with eight ones followed by "
                    + "5, 13, 29, 53 and 105. The common recurrence then gives equality for "
                    + "every natural exponent."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("reznick-2008-dyadic-stern-divisibility"),
                ResolutionKind.Proved)))));

    private static Formula ResultFormula()
    {
        var r = F.Id("r");
        var bound = new Formula.Power(D(2), r);
        return Disp(new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("r"),
            Seq(Mathbb, Grp(F.Id("N"))), Equal(Count(D(2, 2), bound), Count(D(2, 7), bound))));
    }

    private static Formula Count(Formula modulus, Formula bound)
    {
        var n = F.Id("n");
        var stern = new Formula.FunctionCall(FormulaIdentifier.Create("stern"), [n]);
        var condition = Seq(D(0), Sp, Leq, Sp, n, Sp, Lt, Sp, bound, Sp, Land, Sp,
            modulus, Sp, Mid, Sp, stern);
        var indices = Seq(OpenBrace, n, Sp, Mid, Sp, condition, CloseBrace);
        return new Formula.FunctionCall(FormulaIdentifier.Create("card"), [indices]);
    }
}
