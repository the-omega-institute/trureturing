using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Combinatorics;

internal sealed class UlamAnticodeFiveResultDocument : IScribeDocumentDefinition
{
    private const string Certificate = "D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Admissible five-letter Ulam anticodes of diameter at most two have maximum size eighteen and exactly three orbits of maximizers.",
        H("The exact five-letter Ulam anticode classification"),
        Blocks(
            Paragraph(
                Text("Two permutations of five symbols are at Ulam distance at most two exactly when "
                    + "they share an ordered subsequence of length three. A family is admissible if "
                    + "this holds for each pair of distinct members, no ordered triple is common to the "
                    + "whole family, and every radius-one Ulam ball misses some member. "
                    + "Two families lie in the same orbit "
                    + "if a common symbol relabelling and optional simultaneous reversal of positions "
                    + "takes one family to the other.")),
            Describe.Lean(
                DescribeId.Create("ulam-anticode-five-result"),
                DeclarationHandle.Create("D5/S0/Certificates/Combinatorics/UlamAnticodeFiveResult.result"),
                H("Attainment and unique orbit classification"),
                StatementSource.FromAuthor(Disp(ResultStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The displayed statement expands "), Ref(Certificate + ".Result"), Text(".")),
                    Paragraph(
                        Text("Relabel a member to the identity. Only cylinders defined by a triple in "
                            + "the identity can contain the resulting clique. By "),
                        Ref(Certificate + ".check_sound"),
                        Text(", the accepted search tree forces any anchored clique of size at least "
                            + "eighteen that escapes these cylinders to be a target of size eighteen.")),
                    Paragraph(Text("Each representative is admissible and has eighteen members. "
                        + "Transporting the certificate targets through the permutation encoding and undoing "
                        + "the anchoring relabelling gives a representative orbit for each maximizer. "
                        + "Pairwise separation of the representatives makes its index unique."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sun-zhao-ge-2026-ulam-anticode-five"),
                    ResolutionKind.Proved))),
        [DocumentEdge.Dependency.Create(GidRef.Create(Certificate))]));

    private static Formula ResultStatement()
    {
        var family = F.Id("F");
        var index = F.Id("i");
        var other = F.Id("j");
        var families = Call("Family");
        var indices = Call("Fin", D(3));
        var size = Call("Finset.card", family);
        var admissible = Call("Admissible", family);
        var bound = new Formula.Number(18);
        var representative = Call("representative", index);
        var inOrbit = Call("SameOrbit", family, representative);
        var otherOrbit = Call("SameOrbit", family, Call("representative", other));

        var maximum = All("F", families, Implies(admissible, LessEqual(size, bound)));
        var attained = All("i", indices,
            And(Call("Admissible", representative), Equal(Call("Finset.card", representative), bound)));
        var uniqueOrbit = Exists("i", indices,
            And(inOrbit, All("j", indices, Implies(otherOrbit, Equal(other, index)))));
        var classification = All("F", families,
            Implies(admissible, Implies(Equal(size, bound), uniqueOrbit)));
        return And(maximum, And(attained, classification));
    }

    private static Formula Call(string name, params Formula[] arguments)
    {
        var parts = new List<Formula>();
        foreach (var word in name.Split('.'))
        {
            if (parts.Count > 0)
                parts.Add(Dot);
            parts.Add(F.Id(word));
        }

        var head = Seq(Operatorname, Sp, Grp([.. parts]));
        return arguments.Length == 0 ? head : new Formula.Apply(head, [.. arguments]);
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Exists(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), domain, body);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula LessEqual(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.And, Parenthesized(right));

    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(Parenthesized(left), FormulaLogicOperator.Implies, Parenthesized(right));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
}
