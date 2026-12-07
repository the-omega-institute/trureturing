using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.CyclicDifferenceSets;

internal sealed class UnitExistenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/CyclicDifferenceSets/UnitExistence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projection moments and the unit count.",
        H("Projection moments and the unit count"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("projection-unit-count"),
                DeclarationHandle.Create(Module + ".unit_count_lower"),
                H("Projection moments and the unit count"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ArithUnits/alexeevmixon2025forbiddensidon")),
                Blocks(
                    Paragraph(Text("OrderData(v,q,D) means v = q² + q + 1, |D| = q + 1, and each nonzero residue modulo v occurs exactly once as an ordered difference of members of D. Units(D) counts the members invertible modulo v.")),
                    Paragraph(Text("For any positive divisor m of v, write n(i) for the numbers of members projecting to the classes modulo m. The sum of n(i)² counts the ordered pairs with difference in the kernel of projection. It equals k + v/m − 1, the planar case of Baumert–Gordon Theorem 3.1, equation (5), which they credit to Baumert’s Lemma 3.8. The centered second moment is q(1 − 1/m). For m > 1, Cauchy–Schwarz applied to the m − 1 other classes bounds the zero-class discrepancy by (1 − 1/m)√q because all the deviations sum to zero.")),
                    Paragraph(Text("Let P be the distinct prime factors of v and let r = |P|. LowerBound(v,q) is (q + 1) times the product of 1 − 1/p over p in P, minus (2ʳ − 1)√q. Inclusion–exclusion over the classes divisible by individual primes proves this bound. The intersections correspond to projecting modulo the products of the participating primes.")),
                    Paragraph(Text("Writing S for the sum of 1/p over P, the union bound also gives at most (q + 1)S + (r − S)√q nonunits. A strict upper bound below q + 1 supplies a unit."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var q = F.Id("q");
        var d = F.Id("D");
        return Disp(Seq(Bind(Forall, "v", Naturals), D(0), Sp, Lt, Sp, F.Id("v"), Sp, Rightarrow, Sp,
            Bind(Forall, "q", Naturals), Bind(Forall, "D", Call("Finset", Call("ZMod", F.Id("v")))),
            Call("OrderData", F.Id("v"), q, d), Sp, Rightarrow, Sp,
            Call("LowerBound", F.Id("v"), q), Sp, Le, Sp, Call("Units", d)));
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bind(Formula quantifier, string name, Formula type) =>
        Seq(quantifier, Sp, F.Id(name), Sp, InMacro, Sp, type, Comma, Sp);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

}
