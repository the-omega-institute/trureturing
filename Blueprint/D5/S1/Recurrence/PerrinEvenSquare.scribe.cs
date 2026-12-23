using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence;

internal sealed class PerrinEvenSquareDocument : IScribeDocumentDefinition
{
    private const string Result = "D5/S1/Recurrence/PerrinEvenSquare.perrin_even_ne_square";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "No even-index Perrin term is the square of an integer base at least two.",
        H("Square exclusion at even Perrin indices"),
        Blocks(
            Describe.Lean(DescribeId.Create("perrin-even-square-exclusion"),
                DeclarationHandle.Create(Result),
                H("Even-index exclusion for all integer bases at least two"),
                StatementSource.FromAuthor(Exclusion()),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/bagayokodemefaye2026perrinpadovan"),
                    LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/adegoke2019padovanperrin")),
                Blocks(
                    Paragraph(Text(
                        "The even Perrin terms for m from 0 through 5 are 3, 2, 2, 5, 10 and 17. "
                        + "The comparison at larger m uses the roots α, β and the conjugate of β "
                        + "of X³ − X − 1. The real root α lies between 5/4 and 4/3, and the other "
                        + "two roots have squared modulus 1/α. Matching the three seeds and solving "
                        + "the recurrence in both directions gives the sum of the three signed "
                        + "root powers for every integer index.")),
                    Paragraph(Text(
                        "For m ≥ 6 put T = αᵐ and u = |β|ᵐ. Then T > 5 because "
                        + "α⁶ = (α + 1)², and u² = 1/T. The root sum bounds |Rₘ − T| by "
                        + "2u < 9/10. A square R₂ₘ = z² would give |z² − T²| ≤ 2/T. "
                        + "Dividing by z + T ≥ T gives |z − T| ≤ 2/T² < 1/10. "
                        + "Thus |z − Rₘ| < 1 and the two integers coincide.")),
                    Paragraph(Text(
                        "The root product is one, so each product of two roots is the reciprocal "
                        + "of the third. Expanding Rₘ² gives Rₘ² − R₂ₘ = 2R₋ₘ, the signed "
                        + "doubling identity of Adegoke, Theorem 1, equation (1.33). "
                        + "A square would force R₋ₘ = 0. The signed zero "
                        + "classification gives −m = 1, which is impossible for m ≥ 0.")),
                    Paragraph(Text(
                        "This proves the Perrin square case at even indices of Bagayoko, Deme "
                        + "and Faye's Conjecture 4.5. It also excludes every positive even exponent "
                        + "at those indices by taking the proposed square base to be the original "
                        + "base raised to half the exponent. Odd indices, odd prime exponents "
                        + "and the Padovan clause are outside the conclusion."))),
                DescribeRole.Theorem))));

    private static Formula Exclusion()
    {
        var m = F.Id("m");
        var z = F.Id("z");
        var index = new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, m);
        var term = new Formula.Subscript(F.Id("R"), index);
        return Disp(new Formula.BindMany(
            FormulaQuantifier.ForAll,
            [
                new Formula.BoundVariable(FormulaIdentifier.Create("m"), Seq(Mathbb, Grp(F.Id("N")))),
                new Formula.BoundVariable(FormulaIdentifier.Create("z"), Seq(Mathbb, Grp(F.Id("Z")))),
            ],
            new Formula.Logic(
                new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, z),
                FormulaLogicOperator.Implies,
                new Formula.Relation(term, FormulaRelationOperator.NotEqual, new Formula.Power(z, D(2))))));
    }
}
