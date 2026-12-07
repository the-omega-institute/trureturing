using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Factorization.DaoSubadditivity;

internal sealed class Question23Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/mirandanetoqueiroztrajano2026daonumbers");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a commutative Noetherian regular local ring of Krull dimension two with infinite " +
        "residue field, all three Dao numbers are subadditive on finite nonempty products " +
        "of maximal-ideal-primary ideals.",
        H("Subadditivity of Dao numbers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radical-mul-pow"),
                DeclarationHandle.Create("D5/S3/Factorization/DaoSubadditivity/Question23.radical_mul_pow"),
                H("Radical of a shifted ideal"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let R be a commutative ring, let m be a prime ideal, and let I have radical m. " +
                    "For every natural number n, the radical of I times m to the power n equals m."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dao-number"),
                DeclarationHandle.Create("D5/S3/Factorization/DaoSubadditivity/Question23.daoNumber"),
                H("Dao number"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For a maximal-ideal-primary ideal and a choice of fullness, " +
                    "the Dao number is the least nonnegative exponent from which " +
                    "every shift by a power of the maximal ideal has that fullness."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("dao-number-subadditivity"),
                DeclarationHandle.Create("D5/S3/Factorization/DaoSubadditivity/Question23.question23"),
                H("Dao numbers of a finite product"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let R be a commutative Noetherian regular local ring of Krull dimension two " +
                        "with maximal ideal m and infinite residue field. The set S is finite and " +
                        "nonempty. Each I(i) is an ideal with radical m. The product also has radical m. " +
                        "The three indices r correspond in order to m-full, full-m, and weakly m-full.")),
                    Paragraph(Text(
                        "The Dao number of an ideal is the least natural exponent a such that every " +
                        "shift by the kth power of m has the indicated fullness for every k at least a. " +
                        "The three colon conditions on an ideal J are Jm:x = J, J:x = J:m, " +
                        "and Jm:m = J, respectively. In the first two, the condition holds for every " +
                        "lift of a cotangent class on a nonempty basic Zariski open.")),
                    Paragraph(Text(
                        "In the Rees algebra of m, saturation by the positive-degree ideal stabilizes. " +
                        "Avoiding the finitely many associated primes of the saturated quotient " +
                        "selects a nonempty open of parameters. Artin–Rees gives eventual fullness " +
                        "for every primary input. A general regular parameter has a principal ideal " +
                        "ring as quotient. Principal images give the colon identity for a product " +
                        "of two full primary ideals. Full-m and m-full agree on general regular " +
                        "parameters, and backward induction identifies the weakly m-full tail " +
                        "with the m-full tail.")),
                    Paragraph(Text(
                        "At any exponent k at least the sum of the individual thresholds, give each " +
                        "factor its threshold exponent and put all the excess on one factor. " +
                        "Each shifted factor is full and has radical m. Repeated product closure " +
                        "shows fullness of the shift of the product at k, giving the bound for " +
                        "the least exponent of the entire tail."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("miranda-neto-queiroz-trajano-question-2-3"),
                    ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var ring = F.Id("R");
        var index = F.Id("T");
        var set = F.Id("S");
        var i = F.Id("i");
        var family = F.Id("I");
        var kind = F.Id("r");
        var m = Call("maxIdeal", ring);
        var empty = Emptyset;
        var factor = Seq(family, Open, i, Close);
        var member = Seq(i, Sp, InMacro, Sp, set);
        var assumption = new Formula.Logic(
            Seq(set, Sp, Neq, Sp, empty), FormulaLogicOperator.And,
            All("i", set, Equal(Call("rad", factor), m)));
        var bound = new Formula.Relation(
            Dao(kind, m, Seq(new Formula.Subscript(Prod, member), factor)),
            FormulaRelationOperator.LessThanOrEqual,
            Seq(new Formula.Subscript(Sum, member), Dao(kind, m, factor)));
        var implication = new Formula.Logic(
            Seq(Open, assumption, Close), FormulaLogicOperator.Implies, bound);
        return All("R", Seq(Operatorname, Grp(F.Id("RegLocalRing"))),
            Seq(Open, new Formula.Logic(Call("Infinite", Seq(ring, Slash, m)),
                FormulaLogicOperator.And, Equal(Call("dim", ring), D(2))),
                Close, Sp, Longrightarrow, Sp,
                All("T", F.Id("Type"), All("S", Call("Finset", index),
                    All("I", Seq(index, Sp, To, Sp, Call("Ideal", ring)),
                        All("r", Seq(OpenBrace, D(1), Comma, D(2), Comma, D(3), CloseBrace),
                            implication))))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Dao(Formula kind, Formula m, Formula ideal) =>
        Seq(new Formula.Subscript(F.Id("d"), Seq(kind, m)), Open, ideal, Close);

    private static Formula Call(string name, Formula arg) =>
        Seq(Operatorname, Grp(F.Id(name)), Open, arg, Close);
}
