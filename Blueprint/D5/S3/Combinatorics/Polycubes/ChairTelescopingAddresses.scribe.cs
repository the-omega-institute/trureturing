using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class ChairTelescopingAddressesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Twenty levels of bare-chair subdivision and corner telescoping give a unique voxel address.",
        H("Bare-Chair Telescoping Addresses"),
        Blocks(Describe.Lean(DescribeId.Create("chair-telescoping-unique-address"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Polycubes/ChairTelescopingAddresses.unique_address"),
            H("A unique 64-bit word for every voxel at fixed header"),
            StatementSource.FromAuthor(Disp(AddressFormula())), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The function extractLsbPrime takes a word, a low-bit offset, and a width. "
                + "At offset sixty and width four it returns bits sixty through sixty-three. "
                + "A word consists of a four-bit header followed by twenty three-bit digits. "
                + "The decoder reads the low sixty bits and starts in the all-upper orientation. "
                + "On the outer chair, nineteen digits select child placements and the last digit selects the leaf. "
                + "If the last digit selects the missing corner, discard that digit and decode the "
                + "shortened prefix inside the upper corner of the current cube. The bare-chair "
                + "subdivision supplies unique ownership within each shell."))), DescribeRole.Theorem))));

    private static Formula AddressFormula()
    {
        Formula h = F.Id("h"), p = F.Id("p"), w = F.Id("w");
        Formula points = new Formula.TypeArrow(Call("Fin", D(3)), Seq(Mathbb, Grp(F.Id("Z"))));
        Formula inBox = Call("inBox", Seq(D(2), Caret, Grp(Seq(D(2), D(0)))), p);
        Formula highBits = Equal(Call("extractLsbPrime", w, Seq(D(6), D(0)), D(4)), h);
        Formula decoded = Equal(Call("decodeAddress", w), p);
        Formula unique = Call("ExistsUnique", Group(Seq(Bind(w, Call("BitVec", Seq(D(6), D(4)))),
            Sp, Mapsto, Sp, new Formula.Logic(highBits, FormulaLogicOperator.And, decoded))));
        return All(h, Call("BitVec", D(4)), All(p, points,
            new Formula.Logic(inBox, FormulaLogicOperator.Implies, unique)));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. arguments]);
    private static Formula Group(Formula value) => Seq(Open, value, Close);
    private static Formula Bind(Formula variable, Formula type) => Group(Seq(variable, Sp, Colon, Sp, type));
    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, Bind(variable, type), Comma, Sp, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
}
