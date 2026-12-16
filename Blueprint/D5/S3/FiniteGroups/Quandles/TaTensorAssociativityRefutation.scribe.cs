using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.Quandles;

internal sealed class TaTensorAssociativityRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/ta2026glracks");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two tensor bracketings of the two-element trivial quandle, itself, and the "
        + "three-element dihedral quandle are nonisomorphic in Rack and in GLR.",
        H("Nonassociativity of the rack and GL-rack tensor products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ta-tensor-associativity-test"),
                DeclarationHandle.Create(Owner + "claim"),
                H("An objectwise test of associativity"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, Parenthesized(Claim())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "In arXiv:2504.12671v4, §7(7), p. 23, Ta asks whether the ordinary tensor "
                        + "of Definition 6.1 is associative in Rack and GLR. Let T be the two-element "
                        + "trivial quandle and D the dihedral quandle on integers modulo three. "
                        + "Write L for (T ⊗ T) ⊗ D and R for T ⊗ (T ⊗ D). "
                        + "The subscripts r and g denote the bracketings in Rack and GLR. "
                        + "Each existence clause asks for a bijective morphism from the right bracketing "
                        + "to the left. Associativity in either category would imply its corresponding "
                        + "clause. An associator oriented from left to right would have an inverse.")),
                    Paragraph(Text(
                        "Lean writes a ◃ b for Ta's translation s_a(b). The rack term quotient "
                        + "imposes the rack laws and (T1)–(T2) for translations and their inverses. "
                        + "The tensor property in Proposition 6.5 uses bihomomorphisms, whose slices "
                        + "are morphisms as in Definition 6.3. Lean checks the factorization and its "
                        + "uniqueness for every target rack in the same universe.")),
                    Paragraph(Text(
                        "For GLR the inputs have identity unary operation. The GL-rack model uses "
                        + "Definitions 3.1–3.2. A GL-bihomomorphism into any target has unary-fixed "
                        + "values by (T3). Composing the rack lift with the target unary automorphism "
                        + "therefore leaves it unchanged by uniqueness on pure tensors. This gives "
                        + "the GL-rack universal property on the same carrier for all target unary "
                        + "structures in the same universe. Conversely, uniqueness in GLR identifies "
                        + "the unary and identity endomorphisms of a tensor of identity-unary inputs. "
                        + "Applying GL universality to identity-unary targets recovers rack universality."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ta-tensor-associativity-refutation"),
                DeclarationHandle.Create(Owner + "result"),
                H("Neither bracketing admits the required isomorphism"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(Claim())))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Adjoin a point e to D that acts trivially and is fixed by all translations. "
                        + "Call the resulting quandle X. For either bracketing, restriction of a morphism "
                        + "into X to pure triples is injective by two applications of tensor uniqueness. "
                        + "The common comparison set consists of separately homomorphic maps "
                        + "from T × T × D into X. The maps from D to X form a rack under pointwise "
                        + "translations, with closure checked by finite decision. Currying into this "
                        + "rack and then evaluating gives every extension to the left bracketing.")),
                    Paragraph(Text(
                        "The map that sends (1,1,d) to e and all other triples to d is separately "
                        + "homomorphic. A right extension would take 0 ⊗ q to 2 and 1 ⊗ q to 0, "
                        + "where q = s_(1⊗1)(0 ⊗ 0) uses the inner tensor. The trivial first factor "
                        + "would then require s_2(0) = 0, while the target has s_2(0) = 1. "
                        + "The finite Hom set from the right bracketing into X is thus strictly smaller. "
                        + "A surjective morphism from right to left would give an injection in the "
                        + "opposite direction by precomposition, which is impossible. The GL-rack "
                        + "universal-property bridge transfers the same obstruction.")),
                    Paragraph(Text(
                        "This settles the associativity subquestion of §7(7) for both ambient "
                        + "categories. Theorem 6.7 treats the medial tensor. The unital nuclei "
                        + "question is outside the scope of this result."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ta-2026-rack-tensor-associativity"),
                    ResolutionKind.Refuted))), []));

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);

    private static Formula Object(string name, string category) =>
        new Formula.Subscript(F.Id(name), F.Id(category));

    private static Formula ExistsIso(string category) =>
        Parenthesized(Seq(Exists, Sp, F.Id("f"), Sp, Colon, Sp,
            Object("R", category), Sp, To, Sp, Object("L", category), Comma, Sp,
            new Formula.Apply(Seq(Operatorname, Grp(F.Id("Bijective"))), [F.Id("f")])));

    private static Formula Claim() =>
        new Formula.Logic(ExistsIso("r"), FormulaLogicOperator.Or, ExistsIso("g"));
}
