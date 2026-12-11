using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.PathUniformMixing;

internal sealed class CartesianCyclotomicSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/PathUniformMixing/CartesianCyclotomicSeparation.";
    private static readonly LibraryNoteRef Viren =
        LibraryNoteRef.Create("D5/L/Observer/viren2026uniformaveragemixing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The positive frequencies of a power-of-two path are linearly independent together with the constant one over every odd-conductor cyclotomic field.",
        H("Cyclotomic separation for two path factors"),
        Blocks(
            Describe.Lean(DescribeId.Create("complex-cyclotomic-subfield"),
                DeclarationHandle.Create(Prefix + "cyclotomicSubfield"), H("Cyclotomic subfield"),
                StatementSource.FromAuthor(Disp(All("b", Naturals,
                    Equal(Field(F.Id("b")), Seq(Mathbb, Grp(F.Id("Q")), Open,
                        new Formula.Subscript(Zeta, F.Id("b")), Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For b > 0, set ζ_b = exp(2πi/b), a root of order b. At b = 0, Lean's totalized division gives exp(0) = 1, so ζ₀ = 1 and L₀ is the rational subfield of the complex numbers."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("positive-path-index"),
                DeclarationHandle.Create(Prefix + "PositiveIndex"), H("Positive mode labels"),
                StatementSource.FromAuthor(Disp(All("q", Naturals, Equal(LeftLabels(F.Id("q")),
                    Seq(OpenBrace, F.Id("r"), Sp, InMacro, Sp, Naturals, Sp, Mid, Sp,
                        D(1), Sp, Leq, Sp, F.Id("r"), Sp, Leq, Sp,
                        Call("floor", new Formula.Fraction(F.Id("q"), D(2))), Sp, Minus, Sp,
                        D(1), CloseBrace))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The labels are natural numbers. For positive even q, they index the positive adjacency eigenvalues of the path with q − 1 vertices."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("positive-path-frequency"),
                DeclarationHandle.Create(Prefix + "positiveFrequency"), H("Positive path frequencies"),
                StatementSource.FromAuthor(Disp(All("q", Naturals, All("r", LeftLabels(F.Id("q")),
                    Equal(Frequency(F.Id("q"), F.Id("r")), Seq(D(2), Sp, Call("cos",
                        new Formula.Fraction(Seq(Pi, Sp, F.Id("r")), F.Id("q"))))))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The angle for label r is πr/q."))),
                DescribeRole.Definition),
            Paragraph(Text("Let a be a natural number, q = 2^a, and b be an odd natural number. Write L for the cyclotomic subfield of conductor b.")),
            Describe.Lean(DescribeId.Create("positive-frequencies-independent-with-one"),
                DeclarationHandle.Create(Prefix + "one_and_positive_frequencies_independent"),
                H("Independence over the right cyclotomic field"),
                StatementSource.FromAuthor(Disp(ForOddConductor(Call("LinearIndependent",
                    Field(F.Id("b")), Seq(Open, D(1), Comma, Sp,
                        new Formula.Subscript(Seq(Open, Frequency(PathDenominator, F.Id("r")), Close),
                            Seq(F.Id("r"), Sp, InMacro, Sp, LeftLabels(PathDenominator))), Close))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The family is indexed by the positive mode labels and one extra index for the constant 1. Set ζ = ζ₂q = exp(πi/q), which has order 2q. Adjoining ζ to L gives degree q. The field contains roots of both coprime orders, so its rational degree is at least the totient of their product. The minimal polynomial over L divides the cyclotomic polynomial of order 2q, giving the matching upper bound after the tower identity.")),
                    Paragraph(Ref("D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations.root_pair_eq_frequency"),
                        Text(" and ζ^q = −1 express the frequency at r as ζ^r − ζ^(q−r). Both exponents are nonzero. The lower exponents r and the upper exponents q−r are separately injective and their ranges are disjoint. In a vanishing linear combination, the coordinate at exponent zero is the coefficient of 1 and the coordinate at exponent r is the coefficient of the frequency at r. Independence of the first q root powers forces all these coefficients to vanish.")),
                    Paragraph(Text("When b = 1 and q is a power of two with q ≥ 4, L₁ is the rational subfield and Kang's Lemma S19 gives the basis consisting of 1 and these positive frequencies. The power-of-two case of Theorem S20 uses this basis. The extension to coefficients in every odd-conductor cyclotomic field is derived here. [Kang, Lemma S19](https://arxiv.org/html/2609.14463v1#Thmtheorem19) · [Kang, Theorem S20](https://arxiv.org/html/2609.14463v1#Thmtheorem20)"))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-integer-relation-splits"),
                DeclarationHandle.Create(Prefix + "mixed_integer_relation_iff"),
                H("Integer relations split"),
                StatementSource.FromAuthor(Disp(MixedRelationStatement())),
                AssessedProvenance.FromRepo(Viren),
                Blocks(Paragraph(Text("Let c and d be integer coefficients on the left positive mode labels and the right even-mode labels respectively. A right label j ranges from 1 to floor(b/2) and has the signed eigenvalue β_j = 2 cos(2πj/b). The root-pair formula puts each β_j in L. The entire right sum then acts as the coefficient of 1 in the independent left family. This includes conductor b = p² for every odd prime p.")),
                    Paragraph(Text("For q = 8 and b = 9 the left labels are 1, 2 and 3. On the right, write θᵣ = 2 cos(πr/9) for the adjacency eigenvalue at path label r. The signed even modes satisfy βⱼ = θ₂ⱼ and θ₉₋ᵣ = −θᵣ. Thus (β₁, β₂, β₃, β₄) = (θ₂, θ₄, −θ₃, −θ₁). Viren's relation θ₁ = θ₂ + θ₄ at path modulus 9 gives β₁ + β₂ + β₄ = 0. [Viren, §7](https://arxiv.org/html/2612.12347v1#S7.p2.1)")),
                    Paragraph(Ref("D5/S3/Quantum/Dynamics/PathUniformMixing/PrimePowerRelations.sum_frequencies_eq_zero_iff"),
                        Text(" gives all right-hand integer relations. Labels 1, 2 and 4 share folded residue 1 modulo 3, while label 3 has folded residue 0. The mixed integer relation lattice therefore consists exactly of c = 0 and d = (k, k, 0, k) for integers k. In particular β₃ = −1 and β₄ < 0."))),
                DescribeRole.Theorem))));

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Integers => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula PathDenominator => new Formula.Power(D(2), F.Id("a"));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Field(Formula b) => new Formula.Subscript(F.Id("L"), b);
    private static Formula LeftLabels(Formula q) => Call("PositiveIndex", q);
    private static Formula Frequency(Formula q, Formula r) => Call("theta", q, r);
    private static Formula Equal(Formula x, Formula y) => new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula ForOddConductor(Formula body) =>
        All("a", Naturals, All("b", Naturals,
            new Formula.Logic(Call("Odd", F.Id("b")), FormulaLogicOperator.Implies, body)));
    private static Formula Coefficient(string name, string label) =>
        new Formula.Subscript(F.Id(name), F.Id(label));
    private static Formula SumIn(string index, Formula domain, Formula term) =>
        Seq(new Formula.Subscript(Sum, Seq(F.Id(index), Sp, InMacro, Sp, domain)), Sp, term);

    private static Formula MixedRelationStatement()
    {
        Formula left = LeftLabels(PathDenominator);
        Formula right = Call("PathIndex", F.Id("b"));
        Formula leftSum = SumIn("r", left, Seq(Coefficient("c", "r"), Sp, Frequency(PathDenominator, F.Id("r"))));
        Formula rightSum = SumIn("j", right, Seq(Coefficient("d", "j"), Sp, Call("beta", F.Id("b"), F.Id("j"))));
        Formula split = new Formula.Logic(All("r", left, Equal(Coefficient("c", "r"), D(0))),
            FormulaLogicOperator.And, Equal(rightSum, D(0)));
        Formula equivalence = new Formula.Logic(Equal(Seq(leftSum, Sp, Plus, Sp, rightSum), D(0)),
            FormulaLogicOperator.Iff, split);
        return ForOddConductor(All("c", Seq(left, Sp, To, Sp, Integers),
            All("d", Seq(right, Sp, To, Sp, Integers), equivalence)));
    }
}
