using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Steiner;

internal sealed class LinWeightedStarConverseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarConverse.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Estimation/lin2026randomsubtreelengths");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An increasing arithmetic-progression palette gives identifiability of weighted-star probability mixtures exactly through size 2n − 2.",
        H("The sharp cutoff for arithmetic progressions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("parity-collision"), DeclarationHandle.Create(Prefix + "law_collision_of_affine"),
                H("Two distinct mixtures with the same pair-and-tail law"), StatementSource.FromAuthor(Disp(LawCollisionOfAffineFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For n = r + 2 leaves, use palette index i + π(i) at leaf i and take the pushforwards of the uniform laws on even and odd permutations π. This specializes the port construction of Lin's Remark C.2. The indices range from 0 to 2n − 2.")),
                    Paragraph(Text("Fix the order of leaf selection. Exchanging the two permutation images at the first selected leaves interchanges the parity classes and preserves the reading. The sorted diagonal profile occurs only for the identity permutation. Equality of the sum of squared indices with the diagonal sum forces the sum of (i − π(i))² to vanish."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("span-law-collision"), DeclarationHandle.Create(Prefix + "spanLaw_collision_of_affine"),
                H("Two distinct mixtures with the same full subtree-length law"), StatementSource.FromAuthor(Disp(SpanlawCollisionOfAffineFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The cumulative length transformation carries the equal pair-and-tail laws to equal joint subtree-length laws. Both mixing masses are nonnegative and sum to one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-cutoff"), DeclarationHandle.Create(Prefix + "spanLaw_probability_injective_iff_of_affine"),
                H("Exact palette cutoff for affine lengths"), StatementSource.FromAuthor(Disp(SpanlawProbabilityInjectiveIffOfAffineFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Here the formula restricts injectivity to real masses on sorted profiles with nonnegative entries and total one. A positive affine step makes the palette strictly increasing. Up to size 2n − 2 every mixture is identified, and from size 2n − 1 the parity construction gives a collision. A positive start recovers the positive lengths in Lin's model. This gives a class and its exact affine threshold within the classification question in Section 6.1(4)."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lin-2026-weighted-star-mixtures"), ResolutionKind.Proved,
                    [
                        DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanLaw_injective"),
                        DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarSpans.spanSequence_eq_cumulative")
                    ])))));

    private static Formula LawCollisionOfAffineFormula() =>
        Collision("law");

    private static Formula SpanlawCollisionOfAffineFormula() =>
        Collision("spanLaw");

    private static Formula SpanlawProbabilityInjectiveIffOfAffineFormula() =>
        Implies(Lt(Num(0), Id("h")), Implies(Affine(),
        Iff(Call("InjectiveOnProbability", Call("spanLaw", P)), Le(Id("m"), Subtract(Multiply(Num(2), Id("n")), Num(2))))));

    private static Formula Id(string name) => DefinitionDsl.Id(name);

    private static Formula P => Id("palette");

    private static Formula Le(Formula a, Formula b) =>
            new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Lt(Formula a, Formula b) =>
            new Formula.Relation(a, FormulaRelationOperator.LessThan, b);

    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
            new Formula.Logic(a, op, b);

    private static Formula Implies(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);

    private static Formula Iff(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Iff, b);

    private static Formula And(Formula a, Formula b) => Logic(a, FormulaLogicOperator.And, b);

    private static Formula Affine() =>
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("i"), Call("Fin", Id("m")),
                Equal(Call("palette", Id("i")), Add(Id("a"), Multiply(Id("h"), Call("index", Id("i"))))));

    private static Formula Collision(string lawName)
        {
            var mass = Call("Mass", Call("Profile", Id("n"), Id("m")));
            var mu = Id("mu");
            var nu = Id("nu");
            var collision = And(Call("IsProbability", mu), And(Call("IsProbability", nu),
                And(NotEqual(mu, nu), Equal(Call(lawName, P, mu), Call(lawName, P, nu)))));
            return Implies(Le(Subtract(Multiply(Num(2), Id("n")), Num(1)), Id("m")), Implies(Affine(),
                new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("mu"), mass,
                    new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("nu"), mass, collision))));
        }
}
