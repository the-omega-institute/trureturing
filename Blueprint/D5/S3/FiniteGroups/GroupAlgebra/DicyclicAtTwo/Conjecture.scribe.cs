using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo;

internal sealed class ConjectureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/FiniteGroups/GroupAlgebra/DicyclicAtTwo/Conjecture.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/johnstonrumynin2026roggenkamp");

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Instance(string name, Formula argument) =>
        Seq(OpenBracket, F.Id(name), Sp, argument, CloseBracket);

    private static Formula Name(string name) =>
        Seq(name.Split('.').Select(DefinitionDsl.Id).SelectMany((part, index) =>
            index == 0 ? new[] { part } : new[] { Dot, part }).ToArray());

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Name(name), [.. arguments]);

    private static DocumentBlock Mirror(string name, string title, Formula formula, string explanation) =>
        Describe.Lean(DescribeId.Create("johnston-rumynin-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(DefinitionDsl.Text(explanation))),
            DescribeRole.Definition);

    private static Formula All(string name, Formula domain, Formula body) =>
        Bound(Forall, name, domain, body);

    private static Formula Bound(Formula quantifier, string name, Formula domain, Formula body) =>
        Seq(quantifier, Sp, Parenthesized(Seq(F.Id(name), Colon, Sp, domain)), Comma, Sp, body);

    private static Formula At(Formula x, Formula y) => Seq(x, Underscore, Grp(y));
    private static Formula Field(string name) => Seq(Mathbb, Grp(F.Id(name)));
    private static Formula R => F.Id("R");
    private static Formula O => F.Id("O");
    private static Formula G => F.Id("G");
    private static Formula S => F.Id("S");
    private static Formula L => F.Id("L");
    private static Formula P => F.Id("P");
    private static Formula Map => F.Id("f");
    private static Formula Prime => F.Id("p");
    private static Formula PrimeLocal => Call("LocalAt", Prime);
    private static Formula FiniteModule => Call("FGModule", R);
    private static Formula FreeGroup => Call("FreeAbelianGroup", FiniteModule);
    private static Formula Lattice => Call("BasedLattice", O, G);
    private static Formula GroupRing(Formula ring) => Call("MonoidAlgebra", ring, G);
    private static Formula Hom(Formula domain, Formula codomain) =>
        Seq(domain, Sp, Rightarrow, Sp, codomain);

    private static DocumentBlock SourceQuote()
    {
        var positiveGroup = Seq(Field("Q"), G);
        var residueGroup = Seq(At(Field("F"), Prime), G);
        var positiveGrothendieck = Seq(F.Id("G"), Caret, Grp(Plus), Parenthesized(positiveGroup));
        var positiveProjective = Seq(F.Id("K"), Caret, Grp(Plus), Parenthesized(residueGroup));
        return Paragraph(
            DefinitionDsl.Text("“Conjecture 9. The ring "),
            Math(In(Seq(At(Field("Z"), Parenthesized(Prime)), G))),
            DefinitionDsl.Text(" is semiperfect if and only if "),
            Math(In(Seq(Alpha, Parenthesized(positiveGrothendieck)))),
            DefinitionDsl.Text(" ⊇ "),
            Math(In(Seq(Beta, Parenthesized(positiveProjective)))),
            DefinitionDsl.Text(".”"));
    }

    private static Formula Generator(string module) =>
        Call("FreeAbelianGroup.of", F.Id(module));

    private static Formula IsomorphismRelation() =>
        Call("FGModule.Relation", Subtract(Generator("X"), Generator("Y")));

    private static Formula ShortExactRelation() =>
        Call("FGModule.Relation", Subtract(Generator("Y"), Parenthesized(Add(Generator("X"), Generator("Z")))));

    private static Formula ScalarExtensionFormula()
    {
        var index = Seq(L, Dot, Iota);
        var coordMap = Call("LinearMap.compLeft", Call("Algebra.linearMap", O, S), index);
        var vector = Hom(index, O);
        var original = Call("BasedLattice.extend", L, Call("RingHom.id", O), F.Id("g"), F.Id("x"));
        var scalarExtended = Call("BasedLattice.extend", L, Map, F.Id("g"),
            Seq(Map, Sp, Circ, Sp, F.Id("x")));
        var equivariant = All("g", G, All("x", vector,
            Equal(Seq(Map, Sp, Circ, Sp, original), scalarExtended)));
        return new Formula.Logic(Call("BasedLattice.IsScalarExtension", L, Map), FormulaLogicOperator.Iff,
            Parenthesized(Seq(Call("IsBaseChange", S, coordMap), Sp, Land, Sp, Parenthesized(equivariant))));
    }

    private static Formula PositiveInclusionFormula()
    {
        var k = F.Id("k");
        var fraction = F.Id("fraction");
        var residue = F.Id("residue");
        var latticeWitness = Bound(Exists, "L", Lattice, Seq(
            Call("BasedLattice.IsScalarExtension", L, fraction), Sp, Land, Sp,
            Call("BasedLattice.IsScalarExtension", L, residue), Sp, Land, Sp,
            Equal(Call("FGModule.cl", Call("BasedLattice.extendedModule", L, residue)), Call("FGModule.cl", P))));
        var body = All("P", Call("FGModule", GroupRing(k)), Seq(
            Call("Module.Projective", GroupRing(k), Name("P.carrier")), Sp, Implies, Sp, latticeWitness));
        return new Formula.Logic(Call("PositiveInclusion", O, G, k, fraction, residue), FormulaLogicOperator.Iff,
            Parenthesized(body));
    }

    private static Formula ClaimBody()
    {
        var group = F.Id("G");
        var prime = F.Id("p");
        var localRing = DefinitionDsl.Call("LocalAt", prime);
        return Seq(
            Forall, Sp, Parenthesized(Seq(group, Colon, Sp, F.Id("Type"))), Sp,
            Instance("Group", group), Sp, Instance("Finite", group), Sp,
            Parenthesized(Seq(prime, Colon, Sp, Mathbb, Grp(F.Id("N")))), Sp,
            Instance("Fact", DefinitionDsl.Call("Prime", prime)), Comma, Sp,
            new Formula.Logic(
                DefinitionDsl.Call("Semiperfect", DefinitionDsl.Call("MonoidAlgebra", localRing, group)),
                FormulaLogicOperator.Iff,
                DefinitionDsl.Call("PositiveInclusion", localRing, group, DefinitionDsl.Call("ZMod", prime),
                    DefinitionDsl.Call("fractionAt", prime), DefinitionDsl.Call("residueAt", prime))));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive Grothendieck inclusion can hold for a nonsemiperfect local group algebra.",
        H("Johnston–Rumynin Conjecture 9"),
        Blocks(
            Mirror("FGModule", "Finitely generated modules", Seq(FiniteModule, Colon, Sp, F.Id("Type")),
                "For a ring R, a value packages a type with an additive commutative group structure, a left R-module structure, and a proof of finite generation."),
            Mirror("of", "Packaging a finitely generated module",
                Seq(Call("FGModule.of", R, F.Id("M")), Colon, Sp, FiniteModule),
                "For a ring R and a type M with additive commutative group and finitely generated left R-module structures, this packages M with those structures."),
            Mirror("Relation", "Grothendieck relations", Seq(Seq(Name("FGModule.Relation"), OpenBracket, R, CloseBracket), Colon, Sp, Hom(FreeGroup, F.Id("Prop"))),
                "For a ring R this predicate marks elements of the free abelian group arising from isomorphisms and short exact sequences of finitely generated left R-modules."),
            Mirror("iso", "Isomorphism relation", IsomorphismRelation(),
                "For finitely generated left R-modules X and Y, an R-linear equivalence from X to Y gives this relation."),
            Mirror("exact", "Short exact sequence relation", ShortExactRelation(),
                "For finitely generated left R-modules X, Y, and Z, take R-linear maps from X to Y and from Y to Z. The first is injective, the second is surjective, and the range of the first equals the kernel of the second."),
            Mirror("relations", "Subgroup generated by the relations",
                Equal(Call("FGModule.relations", R), Call("AddSubgroup.closure",
                    Seq(OpenBrace, F.Id("x"), Sp, Mid, Sp, Call("FGModule.Relation", F.Id("x")), CloseBrace))),
                "The closure is the additive subgroup of the free abelian group generated by all instances of the relation."),
            Mirror("G0", "Grothendieck group",
                Equal(Call("FGModule.G0", R), Seq(FreeGroup, Slash, Call("FGModule.relations", R))),
                "The quotient imposes isomorphism invariance and additivity in short exact sequences."),
            Mirror("cl", "Class of a module", All("X", FiniteModule,
                    Equal(Call("FGModule.cl", F.Id("X")), new Formula.Apply(Seq(Name("QuotientAddGroup.mk"), Apos),
                        [Call("FGModule.relations", R), Call("FreeAbelianGroup.of", F.Id("X"))]))),
                "The definition is the quotient image of the generator corresponding to X."),
            Mirror("BasedLattice", "Based finite free lattices", Seq(Lattice, Colon, Sp, F.Id("Type")),
                "For a commutative ring O and a group G, a lattice has a finite index type with decidable equality and a multiplicative, identity-preserving map from G to square matrices over O on that index type."),
            Mirror("extend", "Scalar extension of the action",
                All("g", G, All("x", Hom(Seq(L, Dot, Iota), S),
                    Equal(Call("BasedLattice.extend", L, Map, F.Id("g"), F.Id("x")),
                        Seq(Call("RingHom.mapMatrix", Map, Call("L.action", F.Id("g"))), Sp, Cdot, Sp, F.Id("x"))))),
                "Here O and S are commutative rings, G is a group, L is a based lattice over O, and f is a ring homomorphism from O to S. The dot is matrix-vector multiplication."),
            Mirror("extendedModule", "Group algebra module after extension",
                Seq(Call("BasedLattice.extendedModule", L, Map), Colon, Sp, Call("FGModule", GroupRing(S))),
                "For commutative rings O and S, a group G, a based lattice L, and a ring homomorphism f from O to S, this is the finitely generated module associated to the extended representation."),
            Mirror("IsScalarExtension", "Equivariant base change", ScalarExtensionFormula(),
                "For commutative rings O and S, a group G, a based lattice L, and a ring homomorphism f from O to S, use the algebra structure given by f. The first conjunct is tensor base change along the coordinatewise scalar map. The second says that this same map intertwines the original and extended actions."),
            Mirror("PositiveInclusion", "Positive Cartan image in the decomposition image", PositiveInclusionFormula(),
                "Here O and k are commutative rings, G is a group, and the two specified ring homomorphisms map O into the rationals and into k. P ranges over finitely generated projective modules over the residue group algebra. Its class must agree with that of the reduction of a finite free lattice with compatible rational and residue scalar extensions."),
            Mirror("primeAt", "The ideal generated by p",
                All("p", Field("N"), Equal(Call("primeAt", Prime),
                    Call("Ideal.span", Seq(OpenBrace, Call("Int.ofNat", Prime), CloseBrace)))),
                "The generator is the image of the natural number p in the integers."),
            Mirror("instIsPrimeIntPrimeAtOfFactPrime", "Primality of the ideal at p",
                All("p", Field("N"), Seq(Call("Nat.Prime", Prime), Sp, Implies, Sp,
                    Call("Ideal.IsPrime", Call("primeAt", Prime)))),
                "The instance derives primality in the integers from the primality of p in the natural numbers."),
            Mirror("LocalAt", "Localization at p",
                Equal(PrimeLocal, Call("Localization.AtPrime", Call("primeAt", Prime))),
                "For a natural prime p, the denominators are the integers outside the prime ideal generated by p."),
            Mirror("residueAt", "Reduction at p",
                Seq(Call("residueAt", Prime), Colon, Sp, Hom(PrimeLocal, Call("ZMod", Prime))),
                "For a natural prime p, this is the ring homomorphism sending a fraction to the residue of its numerator times the inverse residue of its denominator."),
            Mirror("fractionAt", "Embedding into the rational field",
                Seq(Call("fractionAt", Prime), Colon, Sp, Hom(PrimeLocal, Field("Q"))),
                "For a natural prime p, this is the ring homomorphism given by the same fraction in the rational field."),
            Describe.Lean(
                DescribeId.Create("johnston-rumynin-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The semiperfectness equivalence"),
                StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(SourceQuote(), Paragraph(DefinitionDsl.Text(
                    "For every finite group G and prime p, the conjecture equates semiperfectness of "
                    + "the group algebra over the localization at p with inclusion of the positive Cartan "
                    + "image in the positive decomposition image. The positive classes are represented by "
                    + "actual finitely generated projective residue modules and actual rational modules, respectively. "
                    + "A stable finite free lattice gives the decomposition class by scalar extension to the "
                    + "residue field. Equality of classes uses the Grothendieck group of finitely generated "
                    + "left modules modulo the relations from short exact sequences."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("johnston-rumynin-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The dicyclic counterexample"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(DefinitionDsl.Text(
                    "Take the dicyclic group of order twelve and p equal to two. Every simple module "
                    + "over the residue group algebra is isomorphic to the trivial module or to the "
                    + "two-dimensional module obtained by reducing the Eisenstein lattice. The trivial "
                    + "lattice and the Eisenstein lattice each give an actual rational representation. "
                    + "Additivity along a composition series supplies the class of every finitely generated "
                    + "residue module as a sum of these two classes with nonnegative multiplicities. "
                    + "A direct sum of the corresponding lattices realizes each such class. In particular "
                    + "this realizes the Cartan image of every finitely generated projective. "
                    + "The residue idempotent obstruction gives failure of semiperfectness for the same group and prime."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("johnston-rumynin-2026-semiperfect-group-algebras"),
                    ResolutionKind.Refuted)))));
}
