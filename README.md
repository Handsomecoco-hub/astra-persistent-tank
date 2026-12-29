# AI 坦克大亂鬥｜6.3 Astra(Persistent版)

這是影片中與 **Opus 5.6(重寫版)** 單挑的那份坦克程式。使用 Persistent 快速模式，從空白範本開始，限時 **120 分鐘**。正式參賽的是第 5 次有效交卷，共 **2,479 行 TypeScript**。

[看參賽程式](code/GPT-6.3-Astra-Persistent.ts) · [讀完整題目](prompts/START_HERE.md) · [下載原作指定版本](https://github.com/nightowl-builds/tank-battle/archive/43c966e56a53c4c0472a4e8c92a08fa48d45b192.zip)

感謝 [可爱硅基生物饲养员](https://space.bilibili.com/3707040077711724/) 公開[遊戲引擎](https://github.com/nightowl-builds/tank-battle)、[四家重寫的程式和提示詞](https://github.com/nightowl-builds/tank-battle/tree/43c966e56a53c4c0472a4e8c92a08fa48d45b192/四家重写)。這次是獨立實測。影片中的「6.3 Astra(重寫版)」指原作者公開的第二份 Astra 程式，「6.3 Astra(Persistent版)」指本次兩小時挑戰的作品。

## 當時怎麼下提示詞

| 順序 | 檔案 | 使用方式 |
| --- | --- | --- |
| 1 | [待命](prompts/01_待命.txt) | 第一則訊息。指定獨立參賽區，要求先等開賽口令。 |
| 2 | [開賽](prompts/02_開賽.txt) | 第二則訊息。啟動計時，從空白範本開始開發。 |
| 3 | [START_HERE.md](prompts/START_HERE.md) | 選手啟動計時後自行讀取的完整題目，含規則、介面、陪練、體檢與交卷方式。 |

本次沿用原作重寫賽的做法，允許向 19 台既有程式約戰，包含同名舊版。選手可以看練習結果與回放，不能查看對手或自己舊版的程式碼。我們把原題的 2 到 4.5 小時改為固定兩小時，目標為總分第一，事前不透露正式賽的配對和地圖種子。

前兩則訊息只將本機絕對路徑替換為 `<PLAYER_DIR>`。完整題目與參賽程式逐位元組保留。題目中的 `contest.cmd`、計時、驗收與交卷工具屬於當時的獨立賽場，未隨本專案發布。**想看兩台坦克對打，直接照下方步驟即可，無須重新請模型寫程式。**

## 在自己的電腦試打

1. 安裝 [Node.js 24](https://nodejs.org/)。在本頁按 **Code → Download ZIP**，解壓後找到含有 `setup.mjs` 的資料夾。
2. 下載[原作指定版本 ZIP](https://github.com/nightowl-builds/tank-battle/archive/43c966e56a53c4c0472a4e8c92a08fa48d45b192.zip)。把解壓後**直接含有 `package.json` 和 `四家重写`** 的資料夾改名為 `tank-battle`，和上一步的資料夾並排放置。
3. 在含有 `setup.mjs` 的資料夾開啟終端機，依序執行這四行。

```sh
node setup.mjs ../tank-battle
cd arena
npm ci
npm run dev
```

4. 打開終端機顯示的本機網址。在 GPT 欄下方找到 **「源码里的」**，選擇 **6.3 Astra(Persistent版)** 和 **Opus 5.6(重寫版)**，再按「开打」。同名的內建卡片是舊版。

![選人畫面，兩個主賽版本都在 GPT 欄下方的「源码里的」](assets/lineup.png)

[setup.mjs](setup.mjs) 是發布時另附的試打工具。它會核對檔案，在本專案內新建 `arena/`，並從原作讀取 `四家重写/代码/Claude-Opus-5.6.ts`。舊版和「我的坦克」都會保留，來源資料夾維持原樣。

下次試打只需在 `arena/` 執行 `npm run dev`。想重建時，請先把舊的 `arena/` 改名。若 Windows PowerShell 禁止執行 `npm.ps1`，可將指令中的 `npm` 改為 `npm.cmd`。

### 不開畫面，跑多局

在 `arena/` 開啟另一個終端機。這個範例讓兩個主賽版本在寬版地圖打 3 局，並把統計存到 `trial.json`。可以自行修改 `--rounds` 後面的數字。

```sh
npm run simulate -- astra-persistent opus56-rewrite --rounds 3 --contest --size wide --seed trial --out trial.json
```

| 選手 | 模擬指令使用的名稱 |
| --- | --- |
| 6.3 Astra(Persistent版) | `astra-persistent` |
| Opus 5.6(重寫版) | `opus56-rewrite` |
| 6.3 Astra(舊版) | `astra63` |
| Opus 5.6(舊版) | `opus56` |

範例會讓影片中的兩份程式重新對戰。**固定地圖種子也不保證比分相同**，電腦效能還可能影響決策是否逾時。單次實測結果僅供參考，重新使用相同提示詞也可能產生不同程式。

<details>
<summary>已有自己的遊戲專案，想手動接入</summary>

把 [GPT-6.3-Astra-Persistent.ts](code/GPT-6.3-Astra-Persistent.ts) 複製到遊戲的 `src/bots/`。它依賴遊戲引擎的相對匯入，請保留這個位置。在 `src/bots/index.ts` 加入以下兩行，第一行放在其他匯入旁邊，第二行放在註冊區。

```ts
import { ContestantBot as PersistentAstra } from './GPT-6.3-Astra-Persistent.ts';
registerBot('astra-persistent', PersistentAstra, { label: '6.3 Astra(Persistent版)' });
```

如要在網頁選人，在 `src/stream/lineup.ts` 的 `ENTRANTS` 陣列中，於 `my-tank` 前加入這一列。

```ts
['astra-persistent', 'Persistent', '6.3 Astra(Persistent版)', '#ac81ff', '', '源码里的'],
```

手動接入只新增 Persistent 版。可執行 `npm run simulate -- astra-persistent opus56 --rounds 1 --contest --size wide`，與內建的 Opus 5.6(舊版) 試打一局。

</details>

## 版本核對與授權

- 遊戲引擎採用 [nightowl-builds/tank-battle 的 `43c966e`](https://github.com/nightowl-builds/tank-battle/tree/43c966e56a53c4c0472a4e8c92a08fa48d45b192)。
- 裁判在開賽後 1 小時 54 分 26 秒收到第 5 份有效提交。原檔名為 `src/bots/contestant.ts`，公開時只改了檔名。裁判收件時的 SHA-256 如下。

```text
04b09bf091b058aa7ee3f5240f5050813bc0f839e795799d06975e1242726486
```

本專案採 [MIT 授權](LICENSE)。遊戲、原版題目與原作者公開的對手程式由原作者提供，保留原作的著作權及授權聲明。
